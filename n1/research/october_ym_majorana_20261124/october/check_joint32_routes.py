"""Read actual project objects and compare direct proof routes before and after the 32 substitutions."""
import argparse
from array import array
from collections import defaultdict
import hashlib
import importlib.util
import json
import mmap
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile


def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def inventory(geo, directories):
    # The joint command only imports these three modules and defines no theorem.
    todo=['OctoberRunAcceptanceInventory','OctoberHaarReplay','OctoberChronologicalTrace']
    paths=[]; seen=set(); keys={}; owners=array('I'); offsets=array('I'); duplicates=defaultdict(list)
    while todo:
        mod=todo.pop()
        if mod in seen or mod.split('.',1)[0] in geo.LIBRARIES:
            continue
        seen.add(mod)
        suffix=Path(*mod.split('.')).with_suffix('.olean')
        found=[d/suffix for d in directories if (d/suffix).is_file()]
        if len(found)!=1:
            raise ValueError(('missing or ambiguous object',mod,found))
        path=found[0]; number=len(paths); paths.append(path)
        with path.open('rb') as f,mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as stream:
            todo.extend(sorted(geo.compiled_imports(stream)))
            base=geo.word(stream,80); data=geo.word(stream,88)-base
            items=geo.word(stream,data+16)-base; size=geo.word(stream,items+8)
            assert size==geo.word(stream,items+16)
            for j in range(size):
                offset=geo.word(stream,items+24+8*j)-base
                assert struct.unpack_from('<iHBB',stream,offset) in {(0,32,2,1),(0,32,2,2)}
                key=geo.word(stream,offset+24)
                if key in keys:
                    duplicates[keys[key]].append((number,offset))
                else:
                    keys[key]=len(keys); owners.append(number); offsets.append(offset)
    return paths,keys,owners,offsets,duplicates


def survey(geo, graph, roots, pairs, targets, switched, upper):
    net=graph.reverse(pairs if switched else {},upper)
    results={r:[] for r in roots}
    for original,alternate in targets.items():
        queries=[(graph.ids[original],[])]
        if switched:
            queries.extend([(graph.ids[alternate],[]),(graph.ids[alternate],[graph.ids[original]])])
        for target,avoid in queries:
            parents=geo.readers(net,target,avoid)
            for r in roots:
                results[r].append(geo.route(graph,parents,graph.ids[r]))
    if switched:
        for target,blocked in LOWER_PROOFS.items():
            avoid=[graph.ids[n] for n in blocked]
            parents=geo.readers(net,graph.ids[target],avoid)
            for r in roots:
                results[r].append(geo.route(graph,parents,graph.ids[r]))
    return results


LOWER_PROOFS = {
    'OctoberRecovery.Axial.weighted_elimination':
        ['YM.Next.Rank.Axial.elimination','OctoberRecovery.Axial.elimination'],
    'OctoberRecovery.Axial.charged_product':
        ['YM.Next.Rank.Axial.charged_integral','OctoberRecovery.Axial.charged_integral'],
}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet',type=Path)
    for opt in ('submission','committee','source22','source25','source32','reader','output'):
        parser.add_argument(opt,type=Path)
    parser.add_argument('--driver-sources',type=Path,help='OctoberHaarReplay.lean and OctoberJoint32Replay.lean; defaults to packet')
    args=parser.parse_args(); packet=args.packet; drivers=args.driver_sources or packet
    spec=importlib.util.spec_from_file_location('absolute_graph',packet/'absolute_integral_ancestry/audit.py')
    geo=importlib.util.module_from_spec(spec);spec.loader.exec_module(geo)
    public,stationary=geo.declarations();roots=list(public)
    pairs25=public|stationary|geo.helper.LAST|{geo.ORIGINAL:geo.RECOVERY}
    def local_pairs(path):
        return {orig:'OctoberRecovery.'+alt for alt,orig in re.findall(r'\(\x60\x60([\w.]+),\s*\x60\x60([\w.]+)\)',path.read_text())}
    targets=local_pairs(drivers/'OctoberHaarReplay.lean')|local_pairs(drivers/'OctoberJoint32Replay.lean')
    pairs=pairs25|targets
    assert len(roots)==19 and len(targets)==7 and len(pairs)==32
    kernel_log=args.source32/'OctoberJoint32Replay.log'
    matches=re.findall(r'^KERNEL_REPLACED (\S+) BY (\S+)$',kernel_log.read_text(),re.M)
    if matches!=list(pairs.items()):
        raise ValueError('Substitution order differs from actual joint32 kernel result')
    directories=[args.source32,args.source25,args.source22,args.committee,args.submission/'.lake/build/lib/lean']
    files,ids,owners,offsets,duplicates=inventory(geo,directories)
    print('inventory',len(files),'objects,',len(ids),'names',flush=True)
    # Use the existing kernel-reference fold, natively compiled, in 50 MiB batches.
    # The same exact-name reader rechecks every reported path edge independently.
    with tempfile.TemporaryDirectory() as t:
        scratch=Path(t); selector=scratch/'hashes.txt';selector.write_text(''.join(f'{k}\n' for k in ids))
        def native_rows(_lean,mode,sel,paths,scratch):
            for group in geo.batches(paths):
                listing=scratch/'named-objects.txt';listing.write_text(''.join(str(p.resolve())+'\n' for p in group))
                out=subprocess.run([args.reader,mode,sel,listing],capture_output=True,text=True,check=True)
                for row in out.stdout.splitlines():yield json.loads(row)
        geo.lean_rows=native_rows
        graph=geo.Project(ids,native_rows(None,'edges',selector,files,scratch),set(pairs))
        print('read',len(graph.entries),'references',flush=True)
        paths=[None]; path_ids={None:0}; reports={}; confirmations={}
        for mode,switched in [('submitted',False),('replaced32',True)]:
            lower=survey(geo,graph,roots,pairs,targets,switched,False)
            upper=survey(geo,graph,roots,pairs,targets,switched,True)
            mode_paths=[p for line in lower.values() for p in line if p]
            for r in roots:
                if [len(p) if p else 0 for p in lower[r]]!=[len(p) if p else 0 for p in upper[r]]:
                    raise ValueError(('ambiguous duplicate theorem',mode,r))
            confirmations[mode]=geo.confirm(None,scratch,graph,mode_paths,pairs if switched else {},files,owners,offsets,duplicates)
            reports[mode]={}
            for r,paths_for_root in lower.items():
                result=[]
                for p in paths_for_root:
                    key=tuple(p) if p else None
                    if key not in path_ids:
                        path_ids[key]=len(paths);paths.append(p)
                    result.append(path_ids[key])
                reports[mode][r]=result
            print(mode, 'joint', [bool(p) for p in lower['YangMills.jointExistence']],confirmations[mode],flush=True)
    # Shared names and path table keep all 19 rows compact.
    names=sorted({n for p in paths if p for n in p}); indices={n:i for i,n in enumerate(names)}
    compact=[None if p is None else [indices[n] for n in p] for p in paths]
    support=[packet/'absolute_integral_ancestry'/n for n in ('ReadGeode.lean','audit.py')]+[packet/'run_acceptance/audit.py',packet/'OctoberProofGraph.lean',drivers/'OctoberHaarReplay.lean',drivers/'OctoberJoint32Replay.lean']
    result={'status':'passed','submission_commit':'3456e5e75cf8d4cd558955a5c7638fba2d68f464','module_count':len(files),'project_declarations':len(ids),'duplicate_names':len(duplicates),'differing_duplicate_projections':len(graph.variants),'project_edges_first_record':len(graph.entries),'replacement_pairs':pairs,'target_order':list(targets),'columns_within_each_target':{'submitted':['original'],'replaced32':['original','alternative','alternative_avoiding_original']},'exact_name_witnesses':confirmations,'rows':reports,'names':names,'paths':compact,'code_sha256':{p.name if p.name!='audit.py' else p.parent.name+'/audit.py':sha(p) for p in support},'source32_object_sha256':{p.name:sha(p) for p in files if p.parent==args.source32},'additional_replaced32_columns_avoiding_listed_wrappers':LOWER_PROOFS,'joint_kernel_log_sha256':sha(kernel_log),'checker_sha256':sha(Path(__file__)),'reader_source':'absolute_integral_ancestry/ReadGeode.lean'}
    args.output.write_text(json.dumps(result,separators=(',',':'))+'\n')

if __name__=='__main__':
    sys.dont_write_bytecode=True
    main()
