from pathlib import Path
import hashlib,json,re,sys
here=Path(__file__).resolve().parent
base=here.parent.parent
def digest(x): return hashlib.sha256(x).hexdigest()
def extract(f,n):
 s=f.read_text()
 if n=='DecidablePred oriented':
  text='instance : DecidablePred oriented := fun l => by cases l <;> unfold oriented <;> infer_instance\n'
  assert text in s
  return text
 m=re.search(r'^(?:noncomputable )?(?:def|abbrev|theorem|lemma|inductive) '+re.escape(n)+r'\b',s,re.M)
 assert m,(f,n)
 text=s[m.start():]
 nxt=re.search(r'\n(?=(?:noncomputable )?(?:def|abbrev|theorem|lemma|inductive|instance)\s|/--|/-!|end\b|#print)',text[1:])
 if nxt:text=text[:nxt.start()+1]
 return text.rstrip()+'\n'
for rows,core in [
 ('extracted-declarations.json','TargetBareCloverLiteralRadialCore432.lean'),
 ('extracted-reduced-declarations.json','TargetBareCloverLiteralRadialCoreReduced432.lean'),
 ('extracted-ultra-declarations.json','TargetBareCloverLiteralRadialCoreUltra432.lean'),
 ('extracted-low-reference-declarations.json','TargetBareCloverLiteralLowReference432.lean'),
 ('extracted-30-columns-declarations.json','TargetBareCloverLowPairStrengthFunctionalThin432.lean')]:
 out=(here/core).read_text(); records=json.loads((here/rows).read_text())
 for rec in records:
  f=base/rec['source']
  assert digest(f.read_bytes())==rec['source_sha256'],f
  t=extract(f,rec['name'])
  assert digest(t.encode())==rec['decl_sha256'],(f,rec['name'])
  assert t in out,(core,rec['name'])
 print('PASS exact source/declaration bytes',len(records),core,digest((here/core).read_bytes()))
