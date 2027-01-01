from pathlib import Path
import argparse,json,hashlib,subprocess,collections,re
r=Path(__file__).resolve().parent.parent
pa=argparse.ArgumentParser(description='Exact public port recipe/native YM digest map; no upstream source redistribution')
pa.add_argument('--author-port',type=Path,default=r/'author-port',help='contains assembled project/ and canonical formal/')
pa.add_argument('--git-dir',type=Path,default=r.parent/'repo-cache',help='bare own repository or its .git directory')
pa.add_argument('--output',type=Path,default=Path(__file__).resolve().parent/'native-original-port-crosswalk-20270101.tsv')
pa.add_argument('--graph',type=Path,default=None,help='optional exact native target graph JSON, by import-module names')
pa.add_argument('--graph-output',type=Path,default=None)
args=pa.parse_args()
a=args.author_port; project=a/'project'; formal=a/'formal'
repo=args.git_dir; commit='302c2f812075e1f0d94c76617b6085bc389e34b0'
def h256(b):return hashlib.sha256(b).hexdigest()
def gitblob(b):return hashlib.sha1(f'blob {len(b)}\x00'.encode()+b).hexdigest()
# Public immutable replay recipe tree. Check native local copies against the git blob tree.
raw=subprocess.check_output(['git','--git-dir='+str(repo),'ls-tree','-r','-z',commit,'formal'])
blobs={line.split(b'\t',1)[1].decode():line.split(b'\t',1)[0].split()[2].decode() for line in raw.split(b'\0') if line}
pin=json.loads((formal/'upstream.json').read_text())
assert gitblob((formal/'upstream.json').read_bytes())==blobs['formal/upstream.json']
assert gitblob((formal/'port.py').read_bytes())==blobs['formal/port.py']
unused={m.strip().replace('.','/')+'.lean' for m in (formal/'unused.txt').read_text().splitlines() if m.strip()}
assert gitblob((formal/'unused.txt').read_bytes())==blobs['formal/unused.txt']
for path in pin['removed']:assert not (project/path).exists(),path
def base(path):
 for new,old in pin['adapted'].items():
  if path.startswith(new):return old+path[len(new):]
 return path
# Map all literal local YM module files, not basename; only verified patch/full-copy result are labeled verified.
rows=[];counter=collections.Counter();errors=[]
for p in sorted((project/'YM').rglob('*.lean')):
 path=p.relative_to(project).as_posix(); b=p.read_bytes(); digest=h256(b); e='formal/edits/'+path+'.json'; o='formal/overlay/'+path
 provenance='upstream-copy-local-digest'; recipe='-'; blob='-'; upstream=path; expected='-'
 if e in blobs:
  recb=(a/e).read_bytes(); assert gitblob(recb)==blobs[e]; rec=json.loads(recb)
  provenance='edited-result-verified'; recipe=e;blob=blobs[e];upstream=base(path);expected=rec['result']
  if digest!=expected:errors.append((path,expected,digest))
 elif o in blobs:
  templ=(a/o).read_bytes();assert gitblob(templ)==blobs[o];recipe=o;blob=blobs[o];upstream=base(path)
  if re.search(rb'^--@upstream \d+ \d+$',templ,re.M):provenance='overlay-with-upstream-slices-local-digest'
  else:
   provenance='overlay-full-copy-verified';expected=h256(templ)
   if digest!=expected:errors.append((path,expected,digest))
 elif path in unused:
  provenance='imports-only-local-digest';recipe='formal/unused.txt';blob=blobs[recipe]
 counter[provenance]+=1
 rows.append((path,upstream,digest,provenance,recipe,blob,expected))
if errors:raise SystemExit('MISMATCH '+repr(errors))
out=args.output
out.write_text('module_path\tupstream_path\tnative_local_sha256\tprovenance\tpublic_port_recipe\tpublic_port_recipe_git_blob\trecipe_expected_result_sha256\n'+'\n'.join('\t'.join(x) for x in rows)+'\n')
print('public port commit',commit,'upstream',pin['repository'],pin['commit']);print('rows',len(rows),dict(counter),'errors',len(errors),'SHA256',h256(out.read_bytes()))

if args.graph:
 graph=json.loads(args.graph.read_text())
 keys={m.replace('.','/')+'.lean' for m in graph if m.startswith('YM.')}
 bypath={row[0]:row for row in rows}
 assert keys<=set(bypath), sorted(keys-set(bypath))
 if not args.graph_output: raise SystemExit('--graph-output required with --graph')
 head=out.read_text().splitlines()[0]
 args.graph_output.write_text(head+'\n'+'\n'.join('\t'.join(bypath[k]) for k in sorted(keys))+'\n')
 print('graph SHA256',h256(args.graph.read_bytes()),'total nodes',len(graph),'YM source nodes',len(keys),'YM map SHA256',h256(args.graph_output.read_bytes()))
