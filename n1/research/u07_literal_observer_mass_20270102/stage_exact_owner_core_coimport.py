"""Stage exact common old/native core declarations without editing checkout.
Only the three literal collision families audited here are touched.
Full combined import closure remains incomplete; no native replay claim.
Usage: python stage_exact_owner_core_coimport.py REPO STAGING_DIRECTORY
"""
from pathlib import Path
import argparse, re, subprocess, json, hashlib
p=argparse.ArgumentParser();p.add_argument('repo');p.add_argument('staging');args=p.parse_args()
root=Path(args.repo);dst=Path(args.staging);dst.mkdir(parents=True,exist_ok=True)
pin='45ce40323324dbb3897467e97e394b13cbe824d3'
git=lambda *a: subprocess.check_output(['git','-C',str(root),*a],text=True)
rows={}
for l in git('ls-tree','-r',pin).splitlines():
 meta,path=l.split('\t',1)
 if path.endswith('.lean'):rows.setdefault(Path(path).stem,[]).append((meta.split()[2],path))
def source(name):
 a=rows[name]; assert len({h for h,_ in a})==1,(name,a)
 h,p=a[0];return git('show',pin+':'+p),h,p
def norm(s):
 # These checked common spans have no nested comments.
 return re.sub(r'\s+','',re.sub(r'/-.*?-/', '',s,flags=re.S))
patches={}
old,ho,po=source('ActualOldReverseRawTaggedPredictor432')
nat,hn,pn=source('ActualOldNativeRawTaggedPredictorCore432')
start='structure RawPredictorGeometry'
end='rawSelectedBond432 G U a b hδ'
def core(s):
 i=s.index(start);j=s.index('def rawPredictor432',i);k=s.index(end,j)+len(end)
 return s[i:k],i,k
a,i,k=core(old);b,_,_=core(nat)
assert norm(a)==norm(b),'numeric core not identical'
# Preserve imports, including currently unavailable old physical registration
# dependency. Retain old namespace and exact likelihood wrapper, reconstruct
# the G variable from its original source header (not a changed type).
isdoc=old.rindex('/-- Actual finite lifted geometry',0,i)
vstart=old.index('variable {JN:ℕ}',i)
vend=old.index('def rawPair432',vstart)
patched='import ActualOldNativeRawTaggedPredictorCore432\n'+old[:isdoc]+old[vstart:vend]+old[k:]
assert patched.count('def rawReverseLikelihood432')==1
assert 'structure RawPredictorGeometry' not in patched
patches['ActualOldReverseRawTaggedPredictor432']=(patched,ho,po,'shared raw numerical declarations identical; keep native core and exact old likelihood wrapper')
old,ho,po=source('ActualOldReverseRawPredictorSharedLiftGeometry432')
nat,hn,pn=source('ActualOldNativeRawSharedSiteGeometry432')
def geo(s):
 i=s.index('def actualOldRawPatchUnit432');k=s.index('variable {step:',i)
 return s[i:k],i,k
a,i,k=geo(old);b,_,_=geo(nat)
assert norm(a)==norm(b),'common patch label declarations not identical'
patched='import ActualOldNativeRawSharedSiteGeometry432\n'+old[:i]+old[k:]
assert patched.count('def actualOldRawSharedLiftPredictorGeometry432')==1
patches['ActualOldReverseRawPredictorSharedLiftGeometry432']=(patched,ho,po,'exact shared patch edge/face/instance definitions kept once')
old,ho,po=source('ActualOldRawFrameBoxBound432')
nat,hn,pn=source('ActualOldNativeRawFrameBoxBound432')
key='def actualOldFrameBoxConstant432'
def cst(s):
 i=s.index(key);k=s.index('\n',i);return s[i:k],i,k
a,i,k=cst(old);b,_,_=cst(nat)
assert norm(a)==norm(b)
# Different actual theorem types! Keep native basename and theorem, rename
# only old paper theorem and its verified old consumers.
patched='import ActualOldNativeRawFrameBoxBound432\n'+old[:i]+old[k:]
patched=patched.replace('actualOldRawFrameBoxBound432','actualOldPaperRawFrameBoxBound432')
patches['ActualOldRawFrameBoxBound432']=(patched,ho,po,'one constant, explicit different typed paper theorem name')
for name in ['ActualOldRawTaggedBoundaryRootCompare432','ActualOldRawTaggedFullBoxPhysical432','ActualOldRawTaggedLocalBoxPhysical432']:
 s,h,path=source(name);assert s.count('actualOldRawFrameBoxBound432')==1
 patches[name]=(s.replace('actualOldRawFrameBoxBound432','actualOldPaperRawFrameBoxBound432'),h,path,'exact old paper theorem call; not native variant')
manifest={}
for n,(s,h,path,reason) in patches.items():
 f=dst/(n+'.lean');f.write_text(s)
 sha=hashlib.sha256(f.read_bytes()).hexdigest()
 manifest[n]={'original_blob':h,'original_path':path,'staged_sha256':sha,'reason':reason}
(dst/'manifest.json').write_text(json.dumps({'pin':pin,'staged':manifest,'scope':'static exact common source normalization; no combined native replay'},indent=2)+'\n')
print('PASS',len(patches),'staged source files; exact normalized core, patch definitions, box constant')
