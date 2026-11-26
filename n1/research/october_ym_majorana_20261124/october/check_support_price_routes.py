"""Compare global public reachability with 38 assignments and with the additional neighborhood assignment."""
import argparse
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def load(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ('packet','submission','committee','joint37','supplements','reader','output'):
        ap.add_argument(arg,type=Path)
    ap.add_argument('--joint38-log',type=Path)
    args = ap.parse_args()
    geo=load(args.packet/'absolute_integral_ancestry/audit.py')
    checker=load(args.packet/'check_joint35_routes.py')
    read=lambda path:json.loads(path.read_text())
    old37=read(args.packet/'october_joint37_replay.json')
    pairs37=dict(old37['modules']['OctoberJoint37Replay']['matched_originals'])
    original = 'YM.PhysicalNext.Repeat.Meadow.'
    new = original+'OctoberRecovery.'
    pairs38=pairs37 | {original+'limits':new+'limits'}
    pairs39=pairs38 | {original+'exceeded':new+'exceeded'}
    assert len(pairs39)==39 and len(pairs38)==38
    recorded=read(args.joint37/'result.json')
    assert recorded['exercises']['OctoberJoint37Replay']['kernel_replay']==old37['kernel']
    assert checker.kernel_log(args.joint37/'OctoberJoint37Replay.log',pairs37)['sha256']==old37['modules']['OctoberJoint37Replay']['log_sha256']
    kernel38=checker.kernel_log(args.joint38_log,pairs38) if args.joint38_log else None
    names=['OctoberSupportPrice','OctoberDominatedSlots']
    queries=[original+'exceeded',new+'exceeded',original+'limits',new+'limits',new+'dominated_slots',new+'at_deviation',new+'transfer_price',new+'cover_le_full']
    modes={}; witnesses={}; reached={}; direct_readers={}
    with tempfile.TemporaryDirectory() as td:
        scratch=Path(td);supp=scratch/'supplements';supp.mkdir()
        for name in names:
            shutil.copyfile(args.supplements/(name+'.olean'),supp/(name+'.olean'))
        object_hashes={n:checker.sha(supp/(n+'.olean')) for n in names}
        directories=[supp,args.joint37,args.committee,args.submission/'.lake/build/lib/lean']
        files, ids, owners, offsets, duplicates = checker.inventory(geo,directories,['OctoberJoint37Replay','OctoberSupportPrice'])
        print(f'{len(files)} objects, {len(ids)} declarations',flush=True)
        keys=scratch/'hashes'; keys.write_text(''.join(str(k)+'\n' for k in ids))
        def rows(_lean,mode,selector,files,scratch):
            lst=scratch/'objects.txt'
            for group in geo.batches(files):
                lst.write_text(''.join(str(p.resolve())+'\n' for p in group))
                out=subprocess.run([args.reader,mode,selector,lst],capture_output=True,check=True,text=True,timeout=90)
                yield from (json.loads(s) for s in out.stdout.splitlines())
        geo.lean_rows=rows
        project=geo.Project(ids,rows(None,'edges',keys,files,scratch),set(pairs39))
        print(f'{len(project.entries)} first-record references',flush=True)
        for mode,pairs in [('joint38',pairs38),('with_exceeded',pairs39)]:
            low=None
            for upper in (False,True):
                reverse = project.reverse(pairs,upper)
                data={r:{} for r in checker.ROOTS}; sets={r:[] for r in checker.ROOTS}
                for target in dict.fromkeys(queries+list(pairs)):
                    idx=project.ids[target];ways=geo.readers(reverse,idx)
                    for root in checker.ROOTS:
                        start=project.ids[root]
                        if target in queries:
                            data[root][target]=geo.route(project,ways,start)
                        if target in pairs and ways[start]!=-1:
                            sets[root].append(target)
                limits=project.ids[original+'limits']; starts,edges=reverse
                incoming=sorted(project.names[i] for i in edges[starts[limits]:starts[limits+1]])
                if low is None:
                    low=data; counted=sets; direct_readers[mode]=incoming
                else:
                    assert direct_readers[mode]==incoming and counted==sets
                    assert {r:{n:len(p or []) for n,p in ps.items()} for r,ps in low.items()}=={r:{n:len(p or []) for n,p in ps.items()} for r,ps in data.items()}
            modes[mode]=low; reached[mode]=counted
            witnesses[mode]=geo.confirm(None,scratch,project,[p for d in low.values() for p in d.values() if p],pairs,files,owners,offsets,duplicates)
            print(mode, {root:[len(low[root][n])-1 if low[root][n] else None for n in queries] for root in checker.ROOTS},'reached', {r:len(xs) for r,xs in counted.items()},flush=True)
        record={'status':'passed','submission_commit':old37['submission_commit'],'kernel38_log':kernel38,
                'additional_substitution':[original+'exceeded',new+'exceeded'],'project_objects':len(files),
                'project_declarations':len(ids),'first_record_references':len(project.entries),'duplicate_names':len(duplicates),
                'distinct_duplicate_projections':len(project.variants),'queries':queries,'routes':modes,
                'exact_name_witnesses':witnesses,'direct_readers_of_original_limits':direct_readers,'reachable_assigned_targets':reached,
                'joint37_receipt_sha256':checker.sha(args.joint37/'result.json'),'object_sha256':object_hashes,
                'reader_source_sha256':checker.sha(args.packet/'absolute_integral_ancestry/ReadGeode.lean'), 'checker_sha256':checker.sha(Path(__file__))}
        assert object_hashes=={n:checker.sha(args.supplements/(n+'.olean')) for n in names}, 'Supplement changed during audit'
        args.output.write_text(json.dumps(record,indent=2)+'\n')

if __name__=='__main__':
    main()
