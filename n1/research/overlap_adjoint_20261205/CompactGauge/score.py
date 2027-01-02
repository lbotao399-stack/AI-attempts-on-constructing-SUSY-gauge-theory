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


SU3_PIN = '1ff24982e50a0fb19217a612acbeb74d65baaef3bbdadff5147dc3f9c4442dd0'


def octet(items, scope):
    file = ROOT / 'su3-migration.tsv'
    check(sha256(file.read_bytes()).hexdigest() == SU3_PIN, 'changed SU(3) clauses')
    with file.open(encoding='utf-8', newline='') as f:
        entries = list(csv.reader(f, delimiter='\t'))[1:]
    check([r[0] for r in entries] == list(dict.fromkeys(k.split('.')[0] for k in items)),
          'wrong SU(3) parent order')
    for name, budget, clause in entries:
        children = [k for k in items if k.split('.')[0] == name]
        check(sum(items[k]['weight'] for k in children) == Fraction(budget), name)
        for k in children:
            scope[k][0]['migration'] = clause


def evaluate(items, reviews, root=ROOT, bind=(), su3=False):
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
            if su3:
                check('octet.md#' in row['files'], f'missing SU(3) specialization {key}')
                record += ['SU(3) specialization', SU3_PIN]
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


def report(items, reviews, su3=False):
    accepted = evaluate(items, reviews, su3=su3)
    count = len(accepted)
    total = sum((items[k]['weight'] for k in accepted), Fraction())
    title = 'SU(3)' if su3 else 'compact gauge groups'
    evidence = 'su3.tsv' if su3 else 'reviews.tsv'
    out = ['# Author score for ' + title, '',
           f'**{points(total)}/100** · {count}/103 obligations · {LABEL}', '',
           'The [scope and budgets](SCOPE.md) are fixed. No independent credit is used. See [reopened claims](CHALLENGES.md).',
           f'See [the evidence and reasons]({evidence}) and [prerequisites](gates.tsv).', '',
           ('This specialization includes the [octet requirements](su3-migration.tsv) and [regulator calculation](proofs/octet.md). See the [general score](SCORE.md).' if su3 else 'See also the [separate SU(3) assessment](SU3.md).'), '',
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
    args.add_argument('--su3',action='store_true',help='use the separate octet assessment')
    opts = args.parse_args()
    items, scope = catalog()
    if opts.su3:
        octet(items, scope)
    check(not opts.gate or opts.gate in items, 'unknown gate')
    if opts.gate:
        for node in scope[opts.gate]:
            print(node['id'], node['title'])
            for line in node['acceptance'] + node.get('route_acceptance',{}).get('adjoint_overlap',[]):
                print('-', line)
            for field in ('scope_note','scope_boundary','common_witness_rule','credit_conjunction','credit_refinement_conjunction','migration'):
                if field in node:
                    print(node[field])
        return
    ledger = ROOT/('su3.tsv' if opts.su3 else 'reviews.tsv')
    reviews = {} if opts.baseline else rows(ledger)
    if opts.bind:
        evaluate(items, reviews, bind=opts.bind, su3=opts.su3)
        with ledger.open('w',newline='',encoding='utf-8') as f:
            w = csv.DictWriter(f,fieldnames=['gate','files','grounds','status','receipt'],
                               delimiter='\t',lineterminator='\n')
            w.writeheader()
            w.writerows(reviews[k] for k in items if k in reviews)
    result = report(items,reviews,opts.su3)
    target = ROOT/('SU3.md' if opts.su3 else 'SCORE.md')
    if opts.check:
        check(target.read_text(encoding='utf-8') == result, f'stale {target.name}')
    if opts.bind:
        target.write_text(result,encoding='utf-8')
    print(result.splitlines()[2])


if __name__ == '__main__':
    main()
