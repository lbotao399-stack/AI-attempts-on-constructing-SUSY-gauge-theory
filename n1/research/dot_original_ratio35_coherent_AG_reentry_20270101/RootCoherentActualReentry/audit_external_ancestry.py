from pathlib import Path
import hashlib,json,re
out=Path(__file__).resolve().parent; rest=out.parent; lane=rest/'author-presum-lane/mixed-jets-native'
s=(out/'replay.py').read_text().split('for r in records:\n src=lane/')[0]
scope={'__file__':str(out/'replay.py')};exec(compile(s,str(out/'replay.py'),'exec'),scope)
sha=scope['sha'];resolve=scope['resolve'];imports=scope['imports'];external=scope['external'];reuse=scope['reuse'];by=scope['by'];paths=scope['paths']
full=json.loads((lane/'actual-mixed-canonical-full-plan.json').read_text());fm={r['module']:r for r in full}
std=('Mathlib.','Batteries.','Aesop.','Qq.','ProofWidgets.','Lean.','Init.','Std.','Plausible.','ImportGraph.','LeanSearchClient.')
blocked=set(by)|{'OriginalActualFullIncidentNativeCombined432','OriginalActualSelectedGramWindowBinding851','OriginalActualPhysicalWindowResidual851','OriginalActualPhysicalWindowDecay851','OriginalActualSelectedCovarianceDerived851','OriginalActualNativeInverseShell851'}
result={}; missing={};hazards=[];sbase={}
for r in reuse:
 p=lane/r['priorReceipt'];assert p.is_file() and sha(p)==r['priorReceiptSHA256'],p
 obj=resolve(r['module']);candidates=[lane/fm[r['module']]['source']] if r['module'] in fm else []
 candidates += [p.with_name(r['module']+'.lean')]
 ss=[x for x in candidates if x.is_file() and sha(x)==r['sourceSHA256']]
 if ss:sbase[r['module']]=ss[0]
 else:missing[r['module']]='receipt-pinned source not resolved'
def visit(m,chain):
 if m in result:return
 if m in blocked:hazards.append({'module':m,'chain':chain})
 o=resolve(m)
 if o is None:missing[m]={'why':'object missing','chain':chain};return
 row={'object':str(o.relative_to(rest)),'objectSHA256':sha(o)}
 result[m]=row
 if m.startswith(std) or m in ('Mathlib','Aesop','Batteries','Lean','Init','Std','Qq'):
  row['boundary']='standard library frozen direct object';return
 p=o.with_suffix('.lean')
 if m in sbase:p=sbase[m]
 if not p.is_file():
  q=Path(*m.split('.')).with_suffix('.lean')
  candidates=[d/q for d in paths if (d/q).is_file()]
  if len(candidates)==1:p=candidates[0]
  else:missing[m]={'why':'object companion source absent or ambiguous','chain':chain,'candidates':[str(x) for x in candidates]};return
 row['source']=str(p.relative_to(rest));row['sourceSHA256']=sha(p)
 row['directImports']=imports(p)
 for d in row['directImports']:visit(d,[*chain,m])
for m in sorted(set(external)|set(r['module'] for r in reuse)):visit(m,[])
a={'result':result,'missing':missing,'hazards':hazards,'scope':'actual first-match nonstandard source/object ancestry with standard-library object frontier; not complete global Lean replay'}
(out/'external-ancestry.json').write_text(json.dumps(a,sort_keys=True,indent=2)+'\n')
print('modules',len(result),'nonstandard missing',len(missing),'hazards',len(hazards))
for m,v in missing.items():print('MISSING',m,str(v)[:300])
for x in hazards:print('HAZARD',x)
