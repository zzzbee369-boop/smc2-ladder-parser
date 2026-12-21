#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Omron Sysmac Studio .smc2 工程解析器 —— 导出指定 POU 的完整逻辑。

用法:
    python extract_pou.py <工程.smc2> <POU名称> [--out 输出目录]

原理（与 ebalvis/ExtractSysmac 同源，但补齐了该工具未覆盖的场景）:
    .smc2 是 ZIP。核心元数据在 <GUID>.oem（工程实体树），
    每个实体的数据落在 <GUID>.xml 中:
      * SLWD      —— 变量表，制表符分隔的 ++D= 行
      * Ladder    —— 梯形图，JSON: {"CLs":[元素], "LRI":.., "RRI":.., "VLs":[纵向连线], "CMT":注释}
      * ST        —— <StructuredTextModel><Text>
    实体树给出 GUID -> (POU 名, 类型, 角色) 的确定性映射，不依赖启发式。
"""

import argparse
import html
import json
import os
import re
import sys
import zipfile
import xml.etree.ElementTree as ET
from collections import defaultdict, OrderedDict

# ---------------------------------------------------------------- 基础工具


def split_json_objects(text):
    """拆分拼接在一起的多个顶层 JSON 对象（Sysmac 梯形图常见形态）。"""
    out, lvl, ins, esc, start = [], 0, False, False, 0
    for i, ch in enumerate(text):
        if ins:
            if esc:
                esc = False
            elif ch == '\\':
                esc = True
            elif ch == '"':
                ins = False
        else:
            if ch == '"':
                ins = True
            elif ch == '{':
                if lvl == 0:
                    start = i
                lvl += 1
            elif ch == '}':
                lvl -= 1
                if lvl == 0:
                    out.append(text[start:i + 1])
    return out


def unescape(s):
    return html.unescape(s) if s else ''


class UnionFind:
    def __init__(self):
        self.p = {}

    def find(self, a):
        self.p.setdefault(a, a)
        while self.p[a] != a:
            self.p[a] = self.p[self.p[a]]
            a = self.p[a]
        return a

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.p[ra] = rb


# ---------------------------------------------------------------- 工程读取


class Project:
    def __init__(self, path):
        self.path = path
        self.z = zipfile.ZipFile(path)
        self.names = set(self.z.namelist())
        oem = [n for n in self.names if n.endswith('.oem')]
        if not oem:
            raise SystemExit('未找到 .oem 文件，不是有效的 Sysmac 工程')
        self.prefix = oem[0].rsplit('/', 1)[0] + '/' if '/' in oem[0] else ''
        self.root = ET.fromstring(self.z.read(oem[0]))
        self.entities = {}          # id -> dict
        self.children = defaultdict(list)
        self._walk(self.root, None, [])

    def _walk(self, node, parent_id, path):
        for ch in node:
            if ch.tag == 'Entity':
                eid = ch.get('id')
                ent = {
                    'id': eid,
                    'type': ch.get('type', ''),
                    'subtype': ch.get('subtype', ''),
                    'name': ch.get('name', ''),
                    'path': path + [(ch.get('type', ''), ch.get('name', ''))],
                }
                self.entities[eid] = ent
                self.children[parent_id].append(eid)
                self._walk(ch, eid, ent['path'])
            else:
                self._walk(ch, parent_id, path)

    def read_xml(self, eid):
        fn = self.prefix + eid + '.xml'
        if fn not in self.names:
            return None
        return self.z.read(fn).decode('utf-8', 'ignore')

    def find_by_name(self, name, types=None):
        res = []
        for e in self.entities.values():
            if e['name'] == name and (types is None or e['type'] in types):
                res.append(e)
        return res

    def subtree(self, eid):
        out = []

        def rec(i):
            out.append(i)
            for c in self.children.get(i, []):
                rec(c)
        rec(eid)
        return out


# ---------------------------------------------------------------- SLWD 变量


def parse_slwd(text):
    """解析 SLWD 变量表。返回变量字典列表。"""
    if text is None or '[SLWD' not in text[:40]:
        return []
    vars_, scope, group = [], '', ''
    for raw in text.splitlines():
        line = raw.strip('\r\n')
        if not line:
            continue
        if line.startswith('+GN=') and not line.startswith('++'):
            kv = dict(p.split('=', 1) for p in line.split('\t') if '=' in p)
            scope = kv.get('+GN', '').strip()
            group = kv.get('GVT', '').strip()
            continue
        if not line.startswith('++D='):
            continue
        kv = {}
        for p in line.split('\t'):
            if '=' not in p:
                continue
            k, v = p.split('=', 1)
            kv[k.lstrip('+')] = v
        if 'N' not in kv:
            continue
        vars_.append({
            'name': kv.get('N', ''),
            'type': kv.get('D', ''),
            # 作用域以行内 G= 为准：Sysmac 把 VAR_INPUT/VAR_OUTPUT 混放在
            # 同一个 +GN=VAR_INPUT 分组下，分组头不能代表真实作用域。
            'scope': kv.get('G', '') or scope,
            'group': group,
            'order': int(kv['Ord']) if kv.get('Ord', '').isdigit() else -1,
            'retain': kv.get('R', '') == '1',
            'readonly': kv.get('RO', '') == '1',
            'const': kv.get('Const', '') == '1',
            'address': kv.get('AT', ''),
            'comment': unescape(kv.get('Com', '')),
            'initial': kv.get('IV', ''),
            'ntp': kv.get('NTP', ''),
        })
    return vars_


# ---------------------------------------------------------------- 梯形图分析


COND_FUNCS = {'=', '<>', '<', '>', '<=', '>='}
EDGE_FUNCS = {'Up', 'Down'}


def element_kind(e):
    return e.get('__type', '')


def pins_of(e, direction):
    """返回 (方向) 引脚列表: [(引脚名, 类型, 连接变量, 是否能流)]"""
    out = []
    for p in e.get(direction, []) or []:
        if p.get('__type') == 'PF':
            out.append({'pin': p.get('Arg', ''), 'type': 'POWER',
                        'var': '', 'power': True})
        else:
            out.append({'pin': p.get('Arg', ''), 'type': p.get('Type', ''),
                        'var': p.get('Var', ''), 'power': False})
    return out


def contact_atom(e):
    """触点(LD)的条件原子表达式。"""
    v = e.get('Var', '')
    if e.get('Not'):
        v = 'NOT ' + v
    if e.get('Up'):
        v += '↑'
    elif e.get('Dwn'):
        v += '↓'
    return v


def func_atom(e):
    """条件型函数（比较/边沿）的条件原子表达式；非条件型返回 None。"""
    name = e.get('Name', '')
    if name in COND_FUNCS:
        ins = {p['pin']: p['var'] for p in pins_of(e, 'In') if not p['power']}
        a = ins.get('In1', '?')
        b = ins.get('In2', '?')
        return f'{a} {name} {b}'
    if name in EDGE_FUNCS:
        return f'{"↑" if name == "Up" else "↓"}能流'
    return None


def describe(e):
    """元素的中文描述。"""
    t = element_kind(e)
    if t == 'LD':
        return '触点 ' + contact_atom(e)
    if t == 'ST':
        v = e.get('Var', '')
        if e.get('S'):
            return f'线圈(置位) {v}'
        if e.get('RS'):
            return f'线圈(复位) {v}'
        return f'线圈 {v}'
    if t == 'HL':
        return '连线'
    if t == 'F':
        return f"函数 {e.get('Name', '')}"
    if t == 'FB':
        return f"功能块 {e.get('Name', '')} / 实例 {e.get('Var', '')}"
    if t == 'IST':
        return '内联ST'
    return t


def analyze_rung(rung, index):
    """把一个梯级还原成 行/纵向连线/输出条件 结构。"""
    cells = {}
    for e in rung.get('CLs', []):
        cells[(e.get('X', 0), e.get('Y', 0))] = e

    rows = defaultdict(list)
    for (x, y), e in cells.items():
        rows[y].append((x, e))
    for y in rows:
        rows[y].sort(key=lambda t: t[0])

    # 纵向连线：同一 Ix 为一条线，条目 Y 表示 row Y -> row Y+1 的线段
    vgroups = defaultdict(list)
    for v in rung.get('VLs', []) or []:
        vgroups[v['Ix']].append(v)
    verticals = []
    for ix, vs in vgroups.items():
        xs = {v['X'] for v in vs}
        if len(xs) != 1:
            continue
        ys = sorted(v.get('Y', 0) for v in vs)
        verticals.append({'ix': ix, 'x': vs[0]['X'], 'y0': ys[0], 'y1': ys[-1] + 1})

    # ---- 建立导线节点并合并
    uf = UnionFind()
    LEFT = ('RAIL', -1)
    uf.find(LEFT)
    for y, lst in rows.items():
        cols = [x for x, _ in lst]
        for i, x in enumerate(cols):
            uf.find((x, y))
            uf.find((x + 1, y))
            if i + 1 < len(cols):
                nxt = cols[i + 1]
                for xx in range(x + 1, nxt + 1):
                    uf.union((x + 1, y), (xx, y))
        if cols[0] == 0:
            uf.union((0, y), LEFT)
    for v in verticals:
        for y in range(v['y0'], v['y1'] + 1):
            if (v['x'], y) in uf.p:
                uf.union((v['x'], y), (v['x'], v['y0']))
        # 保险：把该列上实际存在的行全部并到一起
        present = [y for y in range(v['y0'], v['y1'] + 1) if (v['x'], y) in uf.p]
        for y in present[1:]:
            uf.union((v['x'], present[0]), (v['x'], y))

    # ---- 边：元素 = 从 (x,y) 到 (x+1,y)
    edges = defaultdict(list)   # dst -> [(src, atom)]
    elements = []
    for (x, y), e in sorted(cells.items(), key=lambda kv: (kv[0][1], kv[0][0])):
        t = element_kind(e)
        src, dst = uf.find((x, y)), uf.find((x + 1, y))
        atom = None
        if t == 'LD':
            atom = contact_atom(e)
        elif t == 'F':
            atom = func_atom(e)
        edges[dst].append((src, atom))

        item = {
            'x': x, 'y': y, 'type': t, 'desc': describe(e),
            'in_node': str(src), 'out_node': str(dst),
        }
        if t in ('F', 'FB'):
            item['name'] = e.get('Name', '')
            item['instance'] = e.get('Var', '')
            item['in_pins'] = pins_of(e, 'In')
            item['out_pins'] = pins_of(e, 'Out')
            item['pl'] = bool(e.get('PL'))
        if t == 'LD':
            item['var'] = e.get('Var', '')
            item['not'] = bool(e.get('Not'))
            item['edge'] = 'up' if e.get('Up') else ('down' if e.get('Dwn') else '')
        if t == 'ST':
            item['var'] = e.get('Var', '')
            item['mode'] = 'set' if e.get('S') else ('reset' if e.get('RS') else 'out')
        if t == 'IST':
            item['code'] = e.get('TXT', '')
            item['w'] = e.get('W')
            item['h'] = e.get('H')
        elements.append(item)

    # ---- 条件传播（积之和）
    memo, visiting = {}, set()

    def cond(node):
        node = uf.find(node) if node != LEFT else LEFT
        if node == LEFT:
            return {frozenset()}
        if node in memo:
            return memo[node]
        if node in visiting:
            return set()
        visiting.add(node)
        acc = set()
        for src, atom in edges.get(node, []):
            sub = cond(src)
            if atom is None:
                acc |= sub
            else:
                acc |= {frozenset(t | {atom}) for t in sub}
        visiting.discard(node)
        memo[node] = simplify(acc)
        return memo[node]

    # ---- 输出
    outputs = []
    for it in elements:
        t = it['type']
        if t not in ('ST', 'F', 'FB', 'IST'):
            continue
        c = cond((it['x'], it['y']))
        written = []
        if t == 'ST':
            written = [it['var']]
        elif t in ('F', 'FB'):
            written = [p['var'] for p in it['out_pins'] if p['var']]
        elif t == 'IST':
            written = sorted(set(re.findall(
                r'([A-Za-z_\u4e00-\u9fff][\w\u4e00-\u9fff\.\[\]]*)\s*:=', it['code'])))
        outputs.append({
            'x': it['x'], 'y': it['y'], 'type': t,
            'desc': it['desc'], 'writes': written,
            'condition': render_cond(c),
        })

    return {
        'index': index,
        'comment': rung.get('CMT', ''),
        'rows': [{'y': y, 'elements': [
            {'x': x, 'type': element_kind(e), 'desc': describe(e)}
            for x, e in lst]} for y, lst in sorted(rows.items())],
        'verticals': verticals,
        'elements': elements,
        'outputs': outputs,
    }


def simplify(sets):
    """吸收律化简：若存在 S ⊆ T，则 T 被 S 吸收。"""
    lst = sorted(sets, key=len)
    out = []
    for t in lst:
        if any(s <= t for s in out):
            continue
        out.append(t)
    return set(out)


def render_cond(sets):
    if not sets:
        return 'FALSE'
    if frozenset() in sets:
        return 'TRUE'
    prods = []
    for t in sorted(sets, key=lambda s: (len(s), sorted(s))):
        prods.append(' AND '.join(sorted(t)))
    if len(prods) == 1:
        return prods[0]
    return ' OR '.join(f'({p})' if ' AND ' in p else p for p in prods)


# ---------------------------------------------------------------- POU 提取


def extract_pou(proj, pou_name):
    cands = proj.find_by_name(pou_name, types={'Program', 'FunctionBlock', 'Function'})
    if not cands:
        raise SystemExit(f'工程中未找到名为「{pou_name}」的 POU')
    pou = cands[0]

    # 变量
    local_vars, externals = [], []
    for eid in proj.subtree(pou['id']):
        ent = proj.entities[eid]
        if ent['type'] != 'Variables':
            continue
        for v in parse_slwd(proj.read_xml(eid)):
            v['owner'] = ent['name']
            (externals if v['scope'] == 'VAR_EXTERNAL' else local_vars).append(v)

    # 程序段（PouBody）
    sections = []
    for eid in proj.subtree(pou['id']):
        ent = proj.entities[eid]
        if ent['type'] != 'PouBody':
            continue
        text = proj.read_xml(eid)
        rungs = []
        if text:
            body = text.lstrip('\ufeff')
            if body.lstrip().startswith('{'):
                for i, s in enumerate(split_json_objects(body), 1):
                    try:
                        rungs.append(analyze_rung(json.loads(s), i))
                    except json.JSONDecodeError as err:
                        rungs.append({'index': i, 'error': str(err)})
            elif '<StructuredTextModel' in body:
                m = re.search(r'<Text>(.*?)</Text>', body, re.S)
                rungs.append({'index': 1, 'st_code': unescape(m.group(1)) if m else '',
                              'encrypted': 'EncryptedFile' in body})
        sections.append({
            'name': ent['name'], 'id': eid,
            'subtype': ent['subtype'],
            'rung_count': len(rungs),
            'rungs': rungs,
        })

    return {
        'name': pou['name'], 'type': pou['type'], 'subtype': pou['subtype'],
        'id': pou['id'],
        'path': ' / '.join(n for _, n in pou['path'] if n),
        'local_vars': local_vars, 'externals': externals,
        'sections': sections,
    }


def load_globals(proj):
    out = {}
    for e in proj.entities.values():
        if e['type'] == 'Variables' and 'Global' in e['subtype']:
            for v in parse_slwd(proj.read_xml(e['id'])):
                out[v['name']] = v
    return out


def fb_interface(proj, fb_name):
    cands = proj.find_by_name(fb_name, types={'FunctionBlock'})
    if not cands:
        return None
    fb = cands[0]
    iface = {'name': fb_name, 'id': fb['id'], 'inputs': [], 'outputs': [], 'locals': []}
    for eid in proj.subtree(fb['id']):
        if proj.entities[eid]['type'] != 'Variables':
            continue
        for v in parse_slwd(proj.read_xml(eid)):
            if v['scope'] == 'VAR_INPUT':
                iface['inputs'].append(v)
            elif v['scope'] == 'VAR_OUTPUT':
                iface['outputs'].append(v)
            elif v['scope'] in ('VAR', 'VAR_RETAIN'):
                iface['locals'].append(v)
    return iface


# ---------------------------------------------------------------- 报告


def build_markdown(data, globals_, ifaces):
    L = []
    A = L.append
    A(f"# {data['name']} 解析报告\n")
    A(f"- 类型：`{data['type']}` / `{data['subtype']}`")
    A(f"- 实体 GUID：`{data['id']}`")
    A(f"- 工程路径：{data['path']}")
    total_rungs = sum(s['rung_count'] for s in data['sections'])
    A(f"- 程序段：{len(data['sections'])} 个，共 {total_rungs} 个梯级")
    A(f"- 本地变量：{len(data['local_vars'])} 个；外部变量引用：{len(data['externals'])} 个\n")

    A('## 1. 程序段一览\n')
    A('| # | 段名 | 类型 | 梯级数 |')
    A('|---|---|---|---|')
    for i, s in enumerate(data['sections'], 1):
        A(f"| {i} | {s['name']} | {s['subtype']} | {s['rung_count']} |")
    A('')

    A('## 2. 本地变量\n')
    A('| 变量名 | 类型 | 作用域 | 保持 | 初值 | 注释 |')
    A('|---|---|---|---|---|---|')
    for v in sorted(data['local_vars'], key=lambda v: (v['scope'], v['order'], v['name'])):
        A(f"| {v['name']} | {v['type']} | {v['scope']} | "
          f"{'是' if v['retain'] else ''} | {v['initial']} | {v['comment']} |")
    A('')

    A('## 3. 外部变量引用（VAR_EXTERNAL）\n')
    A('| 变量名 | 本地声明类型 | 全局表类型 | 硬件地址 | 注释 |')
    A('|---|---|---|---|---|')
    for v in sorted(data['externals'], key=lambda v: v['name']):
        g = globals_.get(v['name'], {})
        A(f"| {v['name']} | {v['type']} | {g.get('type', '—')} | "
          f"{g.get('address', '') or '—'} | {g.get('comment', '') or v['comment']} |")
    A('')

    if ifaces:
        A('## 4. 依赖的功能块接口\n')
        for fb in ifaces:
            A(f"### {fb['name']}\n")
            for title, key in (('输入 VAR_INPUT', 'inputs'),
                               ('输出 VAR_OUTPUT', 'outputs'),
                               ('内部 VAR', 'locals')):
                if not fb[key]:
                    continue
                A(f'**{title}**\n')
                A('| 引脚 | 类型 | 注释 |')
                A('|---|---|---|')
                for v in fb[key]:
                    A(f"| {v['name']} | {v['type']} | {v['comment']} |")
                A('')

    A('## 5. 梯形图逐梯级还原\n')
    for s in data['sections']:
        A(f"### 5.{data['sections'].index(s) + 1} {s['name']}（{s['rung_count']} 梯级）\n")
        for r in s['rungs']:
            if 'error' in r:
                A(f"**梯级 {r['index']}** 解析失败：{r['error']}\n")
                continue
            if 'st_code' in r:
                A(f"**梯级 {r['index']}**（ST 源码"
                  f"{'，已加密' if r.get('encrypted') else ''}）\n")
                A('```iecst')
                A(r['st_code'])
                A('```\n')
                continue
            head = f"**梯级 {r['index']}**"
            if r['comment']:
                head += f"　注释：{r['comment']}"
            A(head + '\n')
            for row in r['rows']:
                chain = ' → '.join(f"[{e['x']}]{e['desc']}" for e in row['elements'])
                A(f"- 行{row['y']}：{chain}")
            if r['verticals']:
                vs = '；'.join(f"列{v['x']} 连接 行{v['y0']}~行{v['y1']}"
                               for v in sorted(r['verticals'], key=lambda v: (v['x'], v['y0'])))
                A(f"- 纵向连线：{vs}")
            A('')
            A('输出：')
            for o in r['outputs']:
                w = '、'.join(o['writes']) if o['writes'] else '（无写入）'
                A(f"- [行{o['y']} 列{o['x']}] {o['desc']} → 写入 {w}")
                A(f"  - 条件：`{o['condition']}`")
                if o['type'] in ('F', 'FB'):
                    el = next(e for e in r['elements']
                              if e['x'] == o['x'] and e['y'] == o['y'])
                    for d, key in (('IN', 'in_pins'), ('OUT', 'out_pins')):
                        ps = [p for p in el[key] if not p['power']]
                        if ps:
                            A(f"  - {d}：" + '，'.join(
                                f"{p['pin']}={p['var'] or '(空)'}[{p['type']}]" for p in ps))
                if o['type'] == 'IST':
                    el = next(e for e in r['elements']
                              if e['x'] == o['x'] and e['y'] == o['y'])
                    A('  - 内联 ST 代码：')
                    A('    ```iecst')
                    for ln in el['code'].splitlines():
                        A('    ' + ln)
                    A('    ```')
            A('')
    return '\n'.join(L)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('smc2')
    ap.add_argument('pou')
    ap.add_argument('--out', default='.')
    args = ap.parse_args()

    proj = Project(args.smc2)
    data = extract_pou(proj, args.pou)
    globals_ = load_globals(proj)

    fb_names = set()
    for s in data['sections']:
        for r in s['rungs']:
            for e in r.get('elements', []):
                if e['type'] == 'FB' and e.get('name'):
                    fb_names.add(e['name'])
    ifaces = [x for x in (fb_interface(proj, n) for n in sorted(fb_names)) if x]

    os.makedirs(args.out, exist_ok=True)
    base = os.path.join(args.out, data['name'])

    with open(base + '.json', 'w', encoding='utf-8') as f:
        json.dump(data, f, ensure_ascii=False, indent=1)
    with open(base + '_解析报告.md', 'w', encoding='utf-8') as f:
        f.write(build_markdown(data, globals_, ifaces))

    print(f"POU      : {data['name']} ({data['type']}/{data['subtype']})")
    print(f"程序段   : {len(data['sections'])}")
    for s in data['sections']:
        print(f"  - {s['name']}: {s['rung_count']} 梯级")
    print(f"本地变量 : {len(data['local_vars'])}")
    print(f"外部引用 : {len(data['externals'])}")
    print(f"功能块   : {', '.join(sorted(fb_names)) or '—'}")
    print(f"输出     : {base}.json")
    print(f"           {base}_解析报告.md")


if __name__ == '__main__':
    main()
