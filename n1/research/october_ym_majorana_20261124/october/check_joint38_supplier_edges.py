"""Verify exact body edges and compare three public witnesses before and after Meadow.limits."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read(path):
    return json.loads(path.read_text())


def extend(prefix, suffix):
    path = prefix + suffix
    if len(set(path)) != len(path):
        raise ValueError('Compiled witness is not simple')
    return path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('packet', 'submission', 'joint37', 'supplements', 'reader', 'output'):
        parser.add_argument(arg, type=Path)
    parser.add_argument('--joint38', type=Path, help='completed 38-body kernel log')
    args = parser.parse_args()
    m = 'YM.PhysicalNext.Repeat.Meadow.'
    r = 'YM.PhysicalNext.Repeat.Rain.'
    old, new, dominated = m + 'limits', m + 'OctoberRecovery.limits', m + 'OctoberRecovery.dominated_slots'
    compact, uniform = m + 'OctoberRecovery.compact_attenuation', m + 'OctoberRecovery.uniform_weighted_tail'
    exceeded = m + 'exceeded'
    stage = args.submission / '.lake/build/lib/lean/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP'
    routes36 = args.packet / 'joint36_dependency_routes.json'
    routes37 = args.packet / 'joint37_supplier_edges.json'
    split37 = args.packet / 'october_joint37_replay.json'
    portable = read(args.joint37 / 'result.json')
    require(portable['status'] == 'passed' and portable['suite'] == 'joint-37' and
            len(portable['exercises']) == 51 and portable['exercises']['OctoberJoint37Replay']['kernel_replay'] == read(split37)['kernel'],
            'Missing successful portable 37-replacement run')
    route = read(routes37)
    require(sha(routes37) == sha(args.joint37 / routes37.name) and sha(routes36) == route['prior_36_routes_sha256'] and
            sha(args.joint37 / 'OctoberJoint37Replay.log') == route['joint37_kernel_log_sha256'], 'Changed portable 37-body inputs')
    sources = {'OctoberMeadowCashier':args.joint37, 'OctoberDominatedSlots':args.supplements,
               'OctoberCompactAttenuation':args.supplements}
    providers = [stage / 'Rain/Glazing.olean', stage / 'Rain/Innings.olean', stage / 'Meadow/Loft.olean',
                 stage / 'Meadow/Blox.olean', *(d/(n+'.olean') for n,d in sources.items())]
    for p in providers:
        if p.name in route['object_sha256']:
            require(sha(p) == route['object_sha256'][p.name], p.name + ' has changed')
    driver = (args.packet / 'OctoberJoint38Replay.lean').read_text()
    previous_driver = (args.packet / 'OctoberJoint37Replay.lean').read_text()
    pair_pattern = r'\(\x60\x60([\w.]+),\s*\x60\x60([\w.]+)\)'
    require(re.findall(pair_pattern, driver) == re.findall(pair_pattern,previous_driver)+[(new,old)],
            'Driver changed the explicit inherited substitution list')
    require('import OctoberJoint37Replay' in driver and 'import OctoberDominatedSlots' in driver and
            'OctoberCompactAttenuation' not in driver, 'Unexpected local driver imports')
    upper = read(split37)['modules']['OctoberJoint37Replay']['matched_originals']
    old_names = {pair[0] for pair in upper}
    require(len(old_names) == 37 and old not in old_names, '38th name already replaced')
    edge_list = [(r+'glazing',r+'topped'), (r+'topped',r+'above'), (r+'above',m+'cashier'),
                 (m+'cashier',exceeded),(uniform,exceeded),(exceeded,old),(new,dominated),
                 (old,'tendsto_tsum_of_dominated_convergence'),(dominated,'tendsto_tsum_of_dominated_convergence'),
                 (old,'YM.Push.BetaTransport.summable_mass'),(dominated,'YM.Push.BetaTransport.summable_mass'),
                 (compact,dominated),(compact,m+'night'),(compact,m+'furlough'),
                 (compact,'YM.PhysicalNext.Repeat.Yearling.bounty')]
    names = sorted({n for e in edge_list for n in e})
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        wanted, objects = directory/'names.json', directory/'objects.txt'
        wanted.write_text(json.dumps([[n,[[False,s] for s in n.split('.')]] for n in names]))
        objects.write_text(''.join(str(p.resolve())+'\n' for p in providers))
        out = subprocess.run([args.reader,'confirm',wanted,objects],capture_output=True,check=True,text=True,timeout=90)
    parsed = [json.loads(line) for line in out.stdout.splitlines()]
    rows = dict(parsed)
    require(len(rows) == len(parsed), 'Ambiguous exact-name providers')
    for a,b in edge_list:
        types, full = rows[a]
        require(b in full and b not in types, f'Missing exact-name body-only edge {a} → {b}')
    require(all(old not in rows[n][1] for n in (new,dominated,compact)), 'Recovery directly uses original limits')
    submitted = {}
    previous = {}
    proposed = {}
    original_routes = read(routes36)['routes']['submitted']
    for root, p in route['witness_paths'].items():
        initial = original_routes[root][0]
        require(initial[-1] == r+'glazing' and p[-1] == uniform, 'Changed endpoint on preceding witness')
        submitted[root] = extend(initial,[r+'topped',r+'above',m+'cashier',exceeded,old])
        previous[root] = extend(p,[exceeded,old])
        proposed[root] = extend(previous[root],[new,dominated])
    log_hash = None
    if args.joint38:
        data = args.joint38.read_text()
        require(re.findall(r'^KERNEL_REPLACED (\S+) BY (\S+)$',data,re.M) == [tuple(p) for p in upper]+[(old,new)] and
                len(re.findall(r'^KERNEL_REPLACEMENTS_PASS declarations=[1-9][0-9]* external=[1-9][0-9]* replaced=38 aliases=0$',data,re.M))==1,
                'Incomplete 38-body kernel verdict')
        log_hash = sha(args.joint38)
    result = {'status':'passed_exact_name_checks','submission_commit':read(split37)['submission_commit'],
              'kernel38_log_sha256':log_hash,'portable_joint37_replay_sha256':sha(args.joint37/'result.json'),
              'joint36_routes_sha256':sha(routes36),'joint37_routes_sha256':sha(routes37),
              'body_only_edges':edge_list,'substitution_edge':[old,new],
              'witnesses':{'submitted_to_original':submitted,'joint37_to_original':previous,
                          'joint38_map_to_dominated_slots':proposed},'supplements':{},
              'object_sha256':{p.name:sha(p) for p in providers},'reader_source_sha256':sha(args.packet/'absolute_integral_ancestry/ReadGeode.lean'),
              'driver_source_sha256':sha(args.packet/'OctoberJoint38Replay.lean'),'checker_sha256':sha(Path(__file__))}
    for name in ('OctoberDominatedSlots','OctoberCompactAttenuation'):
        compiled_source = args.supplements / (name+'.lean')
        if compiled_source.is_file():
            require(sha(compiled_source) == sha(args.packet / compiled_source.name), 'Compiled source differs from packet')
        log = (args.supplements / (name+'.log')).read_text()
        axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", log)
        expected_axioms = {'propext','Classical.choice','Quot.sound'}
        expected_names = {dominated,new} if name == 'OctoberDominatedSlots' else {compact}
        require({theorem for theorem, _ in axioms} == expected_names and
                all({a.strip() for a in group.split(',')} == expected_axioms for _, group in axioms) and
                not any(marker in log for marker in ('sorryAx','error:','warning:')), 'Unexpected axiom or diagnostic')
        result['supplements'][name] = {typ:sha((args.packet if typ=='source' else args.supplements)/(name+suffix))
                                      for typ,suffix in [('source','.lean'),('object','.olean'),('log','.log')]}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    for mode, roots in result['witnesses'].items():
        print(mode,{root:len(path)-1 for root,path in roots.items()})


if __name__ == '__main__':
    main()
