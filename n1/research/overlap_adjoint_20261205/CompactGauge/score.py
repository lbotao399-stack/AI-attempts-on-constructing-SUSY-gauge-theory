"""Check the separate compact-group author assessment. Python 3.10+."""
from __future__ import annotations
import argparse
import csv
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LOCKS = {
    'SCOPE.md': '893691ac1d3474846ac2835f87d273d50026f4aabfcfa7c7d064592311db8b03',
    'gates.tsv': '5f9d1a503f18ddddbf697e7c156cc49d0d91e5fe5f26243a0b57da83f012b371',
    '../../../milestones/ledger.json': 'e39c7d74f1c539a5c70718b99a474a68bf8badbf0271f85dffbc466b1c5f979f',
}
LIMITS = dict(zip('ABCDEF', (12, 12, 32, 16, 20, 8)))
LABEL = '缺乏交叉检验'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def rows(file):
    with file.open(encoding='utf-8', newline='') as f:
        out = {}
        for record in csv.DictReader(f, delimiter='\t'):
            key = record['gate']
            check(None not in record and key and key not in out, f'bad or repeated entry {key}')
            out[key] = record
        return out


def catalog():
    for name, pin in LOCKS.items():
        check(sha256((ROOT / name).read_bytes()).hexdigest() == pin, f'changed rubric {name}')
    items = rows(ROOT / 'gates.tsv')
    source = json.loads((ROOT / '../../../milestones/ledger.json').read_bytes())
    scope = {}

    def visit(node, parents, fraction):
        seq = parents + [node]
        children = node.get('credit_parts', [])
        if not children:
            key = node['id']
            check(key in items and key not in scope and items[key]['obligation'] == node['title'], key)
            scope[key] = seq
            return Fraction(items[key]['weight']) / fraction
        units = sum(c['credit_units'] for c in children)
        weights = {visit(c, seq, fraction * c['credit_units'] / units) for c in children}
        check(len(weights) == 1, f"changed child proportions {node['id']}")
        return weights.pop()

    for parent in source['milestones']:
        visit(parent, [], Fraction(1))
    check(list(items) == list(scope) and len(items) == 103, 'leaf mismatch')
    for k, entry in items.items():
        entry['weight'] = Fraction(entry['weight'])
        deps = entry['requires']
        entry['requires'] = [] if deps == '-' else deps.split(',')
        req = entry['requires']
        check(entry['weight'] > 0 and len(req) == len(set(req)) and set(req) <= items.keys(), k)
    check(set(items['F10']['requires']) == items.keys() - {'F10'}, 'incomplete final gate')
    for cat, limit in LIMITS.items():
        check(sum(r['weight'] for k,r in items.items() if k[0] == cat) == limit, cat)
    return items, scope


def evaluate(items, reviews, root=ROOT, bind=()):
    """Bind only the explicitly selected self-review rows, including their prerequisites."""
    check(set(bind) <= reviews.keys() <= items.keys(), 'unknown gate')
    active, seen, accepted = set(), set(), {}

    def visit(key):
        if key in seen:
            return
        check(key not in active, 'circular dependencies')
        active.add(key)
        deps = items[key]['requires']
        for dep in deps:
            visit(dep)
        if key in reviews:
            row = reviews[key]
            check(set(row) == {'gate','files','grounds','status','receipt'} and row['gate'] == key, key)
            check(row['status'] == LABEL and row['grounds'].strip(), f'missing assessment {key}')
            check(set(deps) <= accepted.keys(), f'open prerequisite for {key}')
            proofs = {}
            for section in row['files'].split(','):
                name, sep, title = section.partition('#')
                path = root / 'proofs' / name
                check(name == Path(name).name and name.endswith('.md') and sep and title
                      and path.is_file() and path.resolve().parent == (root/'proofs').resolve()
                      and not path.is_symlink(), section)
                data = path.read_bytes()
                check('## ' + title in data.decode().splitlines(), f'missing proof at {section}')
                proofs[section] = sha256(data).hexdigest()
            record = [LOCKS, key, row['grounds'], row['status'], proofs,
                      [(p, accepted[p]) for p in deps]]
            pin = sha256(json.dumps(record, sort_keys=True).encode()).hexdigest()
            if key in bind:
                row['receipt'] = pin
            check(row['receipt'] == pin, f'reopened {key}, proof or dependency changed')
            accepted[key] = pin
        active.remove(key)
        seen.add(key)
    for k in items:
        visit(k)
    return accepted


def points(value):
    x = Fraction(value)
    out = Decimal(x.numerator)/Decimal(x.denominator)
    check(Fraction(out) == x, 'inexact decimal display')
    return format(out,'f')


def report(items, reviews):
    accepted = evaluate(items, reviews)
    count = len(accepted)
    total = sum((items[k]['weight'] for k in accepted), Fraction())
    out = ['# Author score for compact gauge groups', '',
           f'**{points(total)}/100** · {count}/103 obligations · {LABEL}', '',
           'The [scope and budgets](SCOPE.md) are fixed. No independent credit is used. See [reopened claims](CHALLENGES.md).',
           'See [the evidence and reasons](reviews.tsv) and [prerequisites](gates.tsv).', '',
           '| Part | Earned | Budget | Leaves accepted |', '|---|---:|---:|---:|']
    for cat,limit in LIMITS.items():
        keys = [k for k in items if k[0] == cat]
        passed = [k for k in keys if k in accepted]
        out.append(f"| {cat} | {points(sum(items[k]['weight'] for k in passed))} | {limit} | {len(passed)}/{len(keys)} |")
    out += ['', '| Gate | Weight | Self-assessment | Cross-check |', '|---|---:|---|---|']
    for key, item in items.items():
        if key in reviews:
            row = reviews[key]
            links = ', '.join(f'[{name}](proofs/{name})' for name in
                              dict.fromkeys(s.split('#')[0] for s in row['files'].split(',')))
            state = 'Accepted in ' + links
        else:
            state = 'Open'
        out.append(f"| {key} | {points(item['weight'])} | {state} | {LABEL} |")
    return '\n'.join(out) + '\n'


def main():
    args = argparse.ArgumentParser(description=__doc__)
    mode = args.add_mutually_exclusive_group()
    mode.add_argument('--check',action='store_true')
    mode.add_argument('--baseline',action='store_true')
    mode.add_argument('--gate')
    mode.add_argument('--bind',nargs='+',help='explicitly accept only these authored review records')
    opts = args.parse_args()
    items, scope = catalog()
    check(not opts.gate or opts.gate in items, 'unknown gate')
    if opts.gate:
        for node in scope[opts.gate]:
            print(node['id'], node['title'])
            for line in node['acceptance'] + node.get('route_acceptance',{}).get('adjoint_overlap',[]):
                print('-', line)
            for field in ('scope_boundary','common_witness_rule','credit_conjunction'):
                if field in node:
                    print(node[field])
        return
    ledger = ROOT/'reviews.tsv'
    reviews = {} if opts.baseline else rows(ledger)
    if opts.bind:
        evaluate(items, reviews, bind=opts.bind)
        with ledger.open('w',newline='',encoding='utf-8') as f:
            w = csv.DictWriter(f,fieldnames=['gate','files','grounds','status','receipt'],
                               delimiter='\t',lineterminator='\n')
            w.writeheader()
            w.writerows(reviews[k] for k in items if k in reviews)
    result = report(items,reviews)
    target = ROOT/'SCORE.md'
    if opts.check:
        check(target.read_text(encoding='utf-8') == result, 'stale SCORE.md')
    if opts.bind:
        target.write_text(result,encoding='utf-8')
    print(result.splitlines()[2])


if __name__ == '__main__':
    main()
