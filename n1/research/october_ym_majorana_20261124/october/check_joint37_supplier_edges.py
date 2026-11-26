"""Read the new supplier suffix as exact Lean names and join it to the checked 36-body paths."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

def sha(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('packet', 'submission', 'objects', 'reader', 'output'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--joint-receipt', type=Path)
    args = parser.parse_args()
    prior_path = args.packet / 'joint36_dependency_routes.json'
    prior = json.loads(prior_path.read_text())
    old_path = args.packet / 'october_joint36_replay.json'
    original_pairs = json.loads(old_path.read_text())['modules']['OctoberJoint36Replay']['matched_originals']
    new_path = args.joint_receipt or args.packet / 'october_joint37_replay.json'
    joint = json.loads(new_path.read_text())
    stage = args.submission / '.lake/build/lib/lean/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP'
    providers = [args.objects / 'OctoberCompactOffering.olean', stage / 'Rain/Innings.olean',
                 stage / 'Meadow/Loft.olean', stage / 'Meadow/Blox.olean', args.objects / 'OctoberMeadowCashier.olean']
    r = 'YM.PhysicalNext.Repeat.Rain.'
    m = 'YM.PhysicalNext.Repeat.Meadow.'
    old, new, strong = m+'cashier', m+'OctoberRecovery.cashier', m+'OctoberRecovery.uniform_weighted_tail'
    log = args.objects / 'OctoberJoint37Replay.log'
    matched = [list(p) for p in re.findall(r'^KERNEL_REPLACED (\S+) BY (\S+)$', log.read_text(), re.M)]
    if (len(original_pairs) != 36 or matched != original_pairs + [[old,new]]
        or matched != joint['modules']['OctoberJoint37Replay']['matched_originals']
        or not re.search(r'^KERNEL_REPLACEMENTS_PASS declarations=[1-9][0-9]* external=[1-9][0-9]* replaced=37 aliases=0$',
                         log.read_text(), re.M)
        or sha(log) != joint['modules']['OctoberJoint37Replay']['log_sha256']
        or sha(old_path) != joint['joint36_receipt_sha256']
        or sha(providers[-1]) != joint['modules']['OctoberMeadowCashier']['object_sha256']):
        raise ValueError('Joint-kernel inputs disagree with bound receipts')
    body_edges = [
        [r+'OctoberRecovery.compact_offering', r+'topped'], [r+'topped',r+'above'], [r+'above',old],
        [new,strong], *[[strong,m+leaf] for leaf in ('furlough','exceeded','night')],
    ]
    wanted = sorted({name for pair in body_edges for name in pair})
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        selector = folder / 'names.json'
        selector.write_text(json.dumps([[n, [[False,s] for s in n.split('.')]] for n in wanted]))
        listing = folder / 'objects.txt'
        listing.write_text(''.join(str(p.resolve())+'\n' for p in providers))
        output = subprocess.run([args.reader, 'confirm', selector, listing], check=True,
                                capture_output=True, text=True, timeout=90)
    rows = dict(map(json.loads, output.stdout.splitlines()))
    if set(rows) != set(wanted):
        raise ValueError('Missing exact Lean declaration names')
    for source, target in body_edges:
        typed, full = rows[source]
        if target not in full or target in typed:
            raise ValueError(('Missing proof-body edge', source, target))
    if old in rows[strong][1] or old in rows[new][1]:
        raise ValueError('New proof directly references the submitted cashier')
    extension = [r+'topped',r+'above',old,new,strong]
    paths = {}
    for root, row in prior['routes']['replaced36'].items():
        prefix = row[2]
        if prefix[-1] != r+'OctoberRecovery.compact_offering' or old in prefix:
            raise ValueError(('Old witness affected by the new substitution', root))
        paths[root] = prefix + extension
        if len(paths[root]) != len(set(paths[root])):
            raise ValueError(('Not a simple path', root))
    record = {'status':'passed', 'submission_commit':joint['submission_commit'],
              'prior_36_routes_sha256':sha(prior_path), 'joint37_kernel_log_sha256':sha(log),
              'body_edges':body_edges, 'kernel_replacement_edge':[old,new],
              'witness_paths':paths, 'object_sha256':{p.name:sha(p) for p in providers},
              'reader_source_sha256':sha(args.packet / 'absolute_integral_ancestry/ReadGeode.lean'),
              'checker_sha256':sha(Path(__file__))}
    args.output.write_text(json.dumps(record,indent=2)+'\n')
    print({root:len(path)-1 for root,path in paths.items()})

if __name__ == '__main__':
    main()
