from pathlib import Path
from fractions import Fraction as Q
from math import factorial as f
from hashlib import sha256
import json
P=Path('ifleft74-cycle3/product')
B=Path('ifleft74-cycle3/verified.json')
def sha(p):return sha256(p.read_bytes()).hexdigest()
b=json.loads(B.read_text()); rem=Q(b['retained_chain_angular_tail_mixed'])+Q(b['new_corridor_same_law_mixed_omission']); V=Path('ifleft74-cycle3/profile-verified.json'); pr=json.loads(V.read_text()); rem+=Q(pr['same_law_mixed_cost_upper'])
def upper_exp(x,n):
 return sum(x**j/f(j) for j in range(n+1))+x**(n+1)/f(n+1)/(1-x/(n+2))
assert upper_exp(Q(49,5),96)<20000
assert upper_exp(Q(126,65),80)<7
assert upper_exp(Q(16,5),80)<25
assert (P/'cross.log').read_text().splitlines()==['lo all native independent marginal intervals 15288','hi all native independent marginal intervals 15288','mid all native independent marginal intervals 45240']
assert '2216760 intervals' in (P/'cross-shared.log').read_text()
def upper(a):
 v=-((-a.numerator*10**12)//a.denominator)
 return ('-' if v<0 else '')+f'{abs(v)//10**12}.{abs(v)%10**12:012d}'
def gate(p):
 L=p.read_text().splitlines(); co=[]
 for line in L[:-1]:
  x=line.split();assert x[0]=='panel' and x[3]=='finite'
  co.append(tuple(map(Q,(x[1],x[2],x[4]))))
 assert co[0][0]==0 and co[-1][1]==1 and all(a<b for a,b,_ in co)
 assert all(a[1]==b[0] for a,b in zip(co,co[1:]))
 x=L[-1].split();assert x[0]=='total' and x[-2]=='finite' and int(x[4])==len(co)
 u=Q(x[-1]);assert u==max(t for _,_,t in co)
 return u,[[str(a),str(b),upper(t)] for a,b,t in co]
g={}
for n in (145,151):
 for s in (0,1):
  nP=P/(f'gate{s}.log' if n==145 else f'gate151-{s}.log');g[f'{n}/{s}']=gate(nP)
v=max(a for a,_ in g.values()); j=v+rem; assert j<Q('-.08')
A=Path('ifleft74-loop2/product');files=[B,V,*[A/f for f in ('make.py','mat.inc','end.inc','run.cpp','panel.cpp','cross.cpp','den.py','den.txt')],*[P/f for f in ('run.sh','cross.py','mid-join.cpp','low.csv','high.csv','mid.csv','a145.csv','a151.csv','cross.log','cross-shared.log','gate0.log','gate1.log','gate151-0.log','gate151-1.log')]]
print(json.dumps(dict(scope='twelve native left odds with true third cycle, other 62 left odds/exterior held; arbitrary source and p2 axes and independent spectator radials; full selected radial product',p1_radial=['-3/5','3/5'],p2_radial=['-4/5','-5/13'],tensor_bernstein_degree=[144,48,12],raw_overlap_intervals=2216760,independent_native_marginal_comparisons=75816,native_three_panel_proofs={k:a[1] for k,a in g.items()},finite_upper_outward=upper(v),physical_upper_outward=upper(j),three_transfer_costs_outward=[b['retained_chain_angular_tail_mixed'],b['new_corridor_same_law_mixed_omission'],pr['same_law_mixed_cost_upper']],raw_partition_lower_relative_same_spectators_canonical_axis='1/3500000',sha256={str(p):sha(p) for p in files}),indent=2))
