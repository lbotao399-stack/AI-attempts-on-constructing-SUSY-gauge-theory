"""Two highest-weight outer nodes: genuine analytic q/w stencil preparation only."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import subprocess,json,sys
def sha(p):return sha256(Path(p).read_bytes()).hexdigest()
def prep(src,dst,subs):
 p=Path(src);s=p.read_text()
 for a,b in subs:
  assert a in s,(a,src)
  s=s.replace(a,b)
 Path(dst).write_text(s)
def rob(src,dst):
 with open(dst,'w')as f:subprocess.run([sys.executable,'-B','-W','error',src],check=True,stdout=f)
d=json.loads(Path('fifth-spin2-outer-b-highmass-deck.json').read_text())
record=[]
for k in (6,2):
 t=d['outer_nodes'][k];b=list(map(F,t['b_native']));b0,a=b[0],b[2]
 name=f'fifth-spin2-highmass-gj{k}'
 ph=[("'609/641'",repr(str(b0))),("'-200/641'",repr(str(-a))),('F(609,641)',f"F('{b0}')"),('F(200,641)',f"F('{a}')")]
 P=name+'-pressure';prep('fifth-spin2-high95-pressure.py',P+'.py',ph+[('if k>=2','if k>=0')]);rob(P+'.py',P+'.json')
 R=name+'-q28';prep('fifth-spin2-outer-q28.py',R+'.py',ph[2:]);rob(R+'.py',R+'.json')
 Q=name+'-propose';prep('fifth-spin2-secantB-short-find.py',Q+'.py',[('fifth-spin2-secantB-fullpressure.json',P+'.json')]);rob(Q+'.py',Q+'.json')
 C=name+'-cert';prep('fifth-spin2-secantB-short-cert.py',C+'.py',[
 ('fifth-spin2-secantB-fullpressure.json',P+'.json'),('fifth-spin2-secantB-short-find.json',Q+'.json')]);rob(C+'.py',C+'.json')
 c=json.loads(Path(C+'.json').read_text());assert c['actual_needed_native_cells']==1100736 and c['b']==t['b_native']
 record.append(dict(index=k,b=t['b_native'],positive_weight_display=t['positive_physical_weight_display'],fixed_native_cells=1100736,
 min_disk_slack=c['min_disk_slack'],min_normalized_weight=c['min_normalized_weight'],q28_SHA=sha(R+'.json'),w6_SHA=sha(C+'.json')))
print(json.dumps(dict(status='MISSING_OUTER_2_6_DECKS_Q28_W6_CERTIFIED_NO_NATIVE_MARKS',records=record)))
