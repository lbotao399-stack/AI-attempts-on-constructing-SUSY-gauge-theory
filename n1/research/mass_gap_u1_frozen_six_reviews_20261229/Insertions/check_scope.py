"""Static inventory for the frozen local insertion review. Stdout is SOURCES.tsv."""
import csv
import hashlib
import io
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from graphlib import TopologicalSorter

H = '5fa31f37472214c21bc8ca203415ab587ebfae4b'
BASE = 'efbafbcb5022c49b38caa9f1a00ebfb419678dd5'
DIR = 'n1/research/mass_gap_local_insertions_and_contact_bounds_20261229'
TREE = 'add98445978872eb8aa554e19a7332c3e0bca29e'
REPO = sys.argv[1] if len(sys.argv) == 2 else '.'
MANIFEST = 'n1/research/mass_gap_formal_20261227/lake-manifest.json'
PROGRESS = 'n1/research/mass_gap_h1_u1_progress_20261228/'
CHANGED = {'n1/milestones/'+name for name in ('assessment.json','ledger.json','catalog.md')}
CHANGED |= {PROGRESS+'SCORE.md',PROGRESS+'assessment.json'}
READ = {
    '03': {'Score':'75,97','Trajectory':'49-61,219-229','JV':'8-22,58-120,367-386,403-463',
           'Passage':'48-62','Retained':'16-87','Variation':'70-81','Words':'14-99',
           'Correction':'1-8','Square':'18-61','Gauge':'43-77,89-97,201-229',
           'Bonds':'54-159,218-240','Sites':'17-51','Startup':'14-30','Collar':'35-69',
           'Probes':'72-139,145-248','Slice':'50-72','JointLocal':'59-125',
           'Physical':'221-246','Deletions':'62-70,147-165','FE':'113-169,512-568',
           'MatrixHaar':'13-38,64-75','Ward':'425-446'},
    '13': {'Score':'105','Insertions':'18-50','Columns':'49-81','Line':'74-94,467-481',
           'Paired':'50-153','Squares':'40-76','Variation':'50-105,154-210,250-281,305-390',
           'Column':'397-434','Retained':'34-87','Single':'308-332','Raw':'275-301',
           'Joint':'150-206,354-364','Transport':'89-131','Graph':'355-385','Charge':'125-139',
           'Products':'188-224,282-310','Breaking':'265-280,321-339','Comparison':'75-99',
           'Amplitudes':'55-88','Contacts':'156-173'},
    '14': {'Score':'83,105','Map':'16-37,57-81','Bilinear':'49-80,110-160,241-269',
           'Unit':'11-41','Hits':'62-114','RawJoint':'62-84,163-179',
           'LocalRead':'8-45,55-268,270-370,438-502','Retained':'403-434','Local':'55-114'},
    'Paths': {'WardLimits':'84-277,300-347,595-649','Near':'57-214,230-369,380-444',
              'Pairs':'58-195,201-509','Complement':'60-131,189-250','Short':'91-140',
              'Local':'12-16,67-117','Complete':'34-87','Force':'145-248',
              'Endpoint':'55-230','Passage':'39-98','CPaths':'61-384','Column':'432-474',
              'Count':'60-162','LocalTriples':'108-232','Triple':'61-267',
              'Super':'221-229,256-275','Bare':'43-84,87-123','Curvature':'151-185',
              'Modulus':'53-134','WardForce':'123-151','Moments':'102-147,202-297',
              'TwoFaces':'64-166','Table':'10-15,33-36,50-103,259-336','CurrentCorrection':'6-28',
              'E2K0':'15-55','E2Kplus':'15-49','Element':'69-111,152-199',
              'Ordinary':'141-169','Profiles':'67-79','Schedule':'465-530',
              'Historical':'30-45','Erratum':'5-13'}
}
extra = {'AP':('antiperiodic_transfer_dec25','45-64,105-124'),
         'Surface':('equation_surface_dec27','88-105,206-220,430-449')}

def git(*args):
    return subprocess.check_output(['git','-C',REPO,*args])

def require(test, msg):
    if not test:
        raise ValueError(msg)

def oid(kind, data):
    header = f'{kind} {len(data)}\0'.encode()
    return hashlib.sha1(header + data).hexdigest()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def source(path):
    return git('show', H + ':' + path)

def table(data):
    return list(csv.DictReader(io.StringIO(data.decode()), delimiter='\t'))

def inventory():
    entries = git('ls-tree','-r','-t','-z',H,'--',DIR).split(b'\0')
    blobs, trees, children = {}, {}, defaultdict(list)
    for record in filter(None, entries):
        meta, path = record.decode().split('\t')
        mode, typ, sha = meta.split()
        if path != DIR and not path.startswith(DIR+'/'):
            continue
        parent, name = path.rsplit('/',1)
        require((mode,typ) in [('040000','tree'),('100644','blob')],path)
        children[parent].append((name + ('/' if typ == 'tree' else ''),
            (mode.lstrip('0')+' '+name+'\0').encode() + bytes.fromhex(sha)))
        if typ == 'tree':
            trees[path] = sha
        else:
            data = source(path)
            require(oid('blob',data) == sha,path)
            blobs[path] = data
    for path, sha in trees.items():
        raw = b''.join(item for _,item in sorted(children[path]))
        require(oid('tree',raw) == sha,path)
    require(trees[DIR] == TREE and len(trees) == 6 and len(blobs) == 61, 'tree closure')
    return blobs

def local_kinds(code, names, path):
    """Only the simple, top-level declaration syntax in this exact packet."""
    ns, kinds = [], {}
    for line in code.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        if line.startswith('end ') and ns and ns[-1] == line.split()[1]:
            ns.pop()
        m = re.match(r"^(?:local |noncomputable )?(theorem|def|abbrev|structure|instance)\s+([\w.']+)",line)
        if m:
            key = '.'.join(ns + [m[2]])
            require(key not in kinds,(path,key))
            kinds[key] = m[1]
    require(set(names) <= set(kinds),(path,'query absent from declaration scan'))
    require(all(name in names for name,kind in kinds.items() if kind=='theorem'),
            (path,'theorem missing a query'))
    return Counter(kinds[name] for name in names)

def lean_inventory(blobs):
    lock = blobs[DIR+'/sources.json']
    verifier = blobs[DIR+'/verify.py']
    manifest = source(MANIFEST)
    for data in [lock,verifier,manifest]:
        require(digest(data).encode() in blobs[DIR+'/REPLAY.md'], 'replay digest')
    require(all(digest(x).encode() in verifier for x in (lock,manifest)), 'verifier pin')
    spec = json.loads(lock)
    require(len(spec) == 44 and {v['path'] for v in spec.values()} ==
            {p for p in blobs if p.endswith('.lean')}, 'local Lean files')
    graph, prints, groups, kinds = {}, [], Counter(), Counter()
    for mod, meta in spec.items():
        path = meta['path']
        data = blobs[path]
        require(path == DIR+'/'+mod.replace('.','/')+'.lean' and
                digest(data) == meta['sha256'],path)
        code = re.sub(r'/-.*?-/|--[^\n]*','',data.decode(),flags=re.S)
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b',code),path)
        imports = re.findall(r'^import\s+(\S+)',code,re.M)
        local = [x for x in imports if x.partition('.')[0] not in ('Mathlib','Lean','Init','Batteries')]
        require(local == meta['imports'] and all(x in spec for x in local),path)
        graph[mod] = local
        names = re.findall(r"^#print axioms\s+([\w.']+)\s*$",code,re.M)
        require(len(names) == meta['prints'] and all('.' in n for n in names),path)
        kinds.update(local_kinds(code,names,path))
        prints.extend((n,mod) for n in names)
        groups[re.match(r'XuGap\.(Sprint\d+|Contact|LocalInsertionBounds)',mod)[1]] += len(names)
    tuple(TopologicalSorter(graph).static_order())
    reached, stack = set(), ['XuGap.LocalInsertionBounds']
    while stack:
        item = stack.pop()
        if item not in reached:
            reached.add(item)
            stack.extend(graph[item])
    require(reached == set(graph), 'umbrella imports')
    stated = [(r['declaration'],r['module']) for r in table(blobs[DIR+'/declarations.tsv'])]
    require(len(set(n for n,m in prints)) == len(prints) == 274 and
            sorted(prints) == sorted(stated),'declaration index')
    print('61 blobs, 6 trees including root, 44 Lean sources, 274 distinct requests',
          dict(groups),file=sys.stderr)
    require(kinds == {'theorem':229,'def':39,'instance':3,'structure':2,'abbrev':1},kinds)
    print('Textual declaration kinds matched to queries',dict(kinds),file=sys.stderr)
    return manifest

def main():
    blobs = inventory()
    manifest = lean_inventory(blobs)
    inputs, selections, lengths = {}, defaultdict(list), {}
    for family, chosen in READ.items():
        rows = table(blobs[DIR+'/'+family+'/SOURCES.tsv'])
        require(set(chosen) <= {r['key'] for r in rows},family)
        for row in rows:
            path, key = row['path'],row['key']
            require(row.get('snapshot',row.get('commit')) == BASE,path)
            inputs.setdefault(path,[]).append((row.get('git_blob',row.get('blob')),row['sha256']))
            if family == 'Paths':
                lengths[path] = int(row['lines'])
            if key in chosen:
                selections[path].append((family+'/'+key,chosen[key]))
    for key,(stem,lines) in extra.items():
        path = 'n1/research/overlap_adjoint_20261205/overlap_'+stem+'.md'
        selections[path].append((key,lines))
    output = csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
    output.writerow(('scope','path','commit','blob','sha256','lines'))
    def write(tag,path,data,lines):
        if lines:
            for span in lines.split(','):
                lo,hi = int(span.split('-')[0]),int(span.split('-')[-1])
                require(1 <= lo <= hi <= len(data.splitlines()),(path,span))
        output.writerow((tag,path,H,oid('blob',data),digest(data),lines or "-"))
    for path,data in sorted(blobs.items()):
        write('declaration scope' if path.endswith('.lean') else 'packet',path,data,
              '1-'+str(len(data.splitlines())))
    write('manifest digest',MANIFEST,manifest,'')
    changed = set()
    for path in sorted(set(inputs)|set(selections)):
        data = source(path)
        pair = (oid('blob',data),digest(data))
        if path in inputs:
            require(len(set(inputs[path])) == 1,path)
            if pair != inputs[path][0]:
                changed.add(path)
            elif path in lengths:
                require(len(data.splitlines()) == lengths[path],path)
        for key,lines in selections.get(path,[('register digest only','')]):
            if path in changed:
                key += ' (differs from register)'
            write(key,path,data,lines)
    count = sum(map(len,inputs.values()))
    discrepancies = sum(len(inputs[path]) for path in changed)
    require((count,len(inputs),discrepancies) == (140,105,8) and changed == CHANGED,changed)
    print(H, TREE, file=sys.stderr)
    print('Frozen files compared to upstream register strings at', BASE, file=sys.stderr)
    print('140 rows / 105 distinct paths. 132 rows / 100 paths match blob and SHA-256.',
          file=sys.stderr)
    for path in sorted(changed):
        print('Changed metadata',len(inputs[path]),path,file=sys.stderr)
    print('Static checks only. No Lean run.',file=sys.stderr)

if __name__ == '__main__':
    main()
