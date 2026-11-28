"""Prepare one exact new physical b endpoint without launching any native work."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json,subprocess,sys
def sh(p):return sha256(Path(p).read_bytes()).hexdigest()
def make(src,dest,edits):
 s=Path(src).read_text()
 for a,b in edits:
  assert a in s,(a,src)
  s=s.replace(a,b)
 Path(dest).write_text(s)
def run(py,j):
 with open(j,'w')as p:
  subprocess.run([sys.executable,'-B','-W','error',py],stdout=p,check=True)
p=Path('fifth-spin2-outer-b-signed-secant.json')
j=json.loads(p.read_text());vec=list(map(F,j['target_endpoint_b']));b0,_,b1,_=vec
assert vec[1]==vec[3]==0 and b0*b0+b1*b1==1
T='fifth-spin2-secantB'
ph=[("'609/641'",repr(str(b0))),("'-200/641'",repr(str(-b1))),('F(609,641)',f'F({b0.numerator},{b0.denominator})'),('F(200,641)',f'F({b1.numerator},{b1.denominator})')]
A=T+'-pressure';make('fifth-spin2-high95-pressure.py',A+'.py',ph);run(A+'.py',A+'.json')
B=T+'-receiver';make('fifth-spin2-high95-positive-receiver.py',B+'.py',[
 ('fifth-spin2-high95-pressure.json',A+'.json'),(sh('fifth-spin2-high95-pressure.json'),sh(A+'.json'))]);run(B+'.py',B+'.json')
C=T+'-q28';make('fifth-spin2-outer-q28.py',C+'.py',ph[2:]);run(C+'.py',C+'.json')
D=T+'-native';make('fifth-spin2-outer-q28-native.py',D+'.py',[
 ("QIDX=int(os.environ['Q28_INDEX']);assert 0<=QIDX<7","QIDX=int(os.environ['Q28_INDEX']);QTIER=int(os.environ['Q28_TIER']);assert 0<=QIDX<7 and 0<=QTIER<4"),
 ("['groups'][3]","['groups'][QTIER]"),('fifth-spin2-outer-q28.json',C+'.json'),(sh('fifth-spin2-outer-q28.json'),sh(C+'.json')),
 ('fifth-spin2-high95-positive-receiver.json',B+'.json'),(sh('fifth-spin2-high95-positive-receiver.json'),sh(B+'.json')),*ph[2:]])
M=T+'-merge-row';make('fifth-spin2-high95-merge.py',M+'.py',[
 ('fifth-spin2-high95-pressure.py',A+'.py'),(sh('fifth-spin2-high95-pressure.py'),sh(A+'.py')),
 ('fifth-spin2-high95-positive-receiver.json',B+'.json'),(sh('fifth-spin2-high95-positive-receiver.json'),sh(B+'.json')),*ph[2:]])
q=json.loads(Path(C+'.json').read_text());w=json.loads(Path(B+'.json').read_text())
assert q['b0']==str(b0) and sum(len(a['rows'])for a in q['groups'])==28 and w['weight_min_lower']>0
print(json.dumps(dict(status='ONE_NONLOCAL_E07_ENDPOINT_PREPARED_NOT_EXECUTED',b=list(map(str,vec)),q_nodes=28,w_native_rows=112,cells=2935296,
 q28_tier_weights=[g['positive_weight_display'] for g in q['groups']],w_pressure_min_weight=w['weight_min_lower'],
 exact_W_receiver_SHA=sh(B+'.json'),exact_q_receiver_SHA=sh(C+'.json'),execute_only_when_CPU_slot_available=True)))
