from pathlib import Path
from fractions import Fraction as Q
from math import comb, factorial, prod, isqrt
from functools import lru_cache
from collections import deque
import json
p=Path('native48_orbit_shell_sixth_halves.py').read_text();exec(p[p.index('def bb('):p.index('def angular(')])
exec(Path('native48_orbit_shell_sixth_remainder_data.py').read_text().split('n=int(sys.argv')[0])
x=(1,7,4,3);mark_near=(5,6,3,3); ydel=(1,7,4,4)
Z=(X-set(map(tuple,D['boundary'])))|Q0
Y={y for q in Z for y in fin[q]}-{ydel}
assert len(Z)==69 and len(Y)==262 and set(neighbors(ydel))&Z=={x}
assert all(co(q,y)==(1,0) for y in Y for q in set(neighbors(y))&Z if len(set(neighbors(y))&Z)>1)
bad=sorted((q,y) for y in Y for q in set(neighbors(y))&Z if co(q,y)!= (1,0))
assert len(bad)==2 and all(co(q,y)==(-1,0) for q,y in bad)
nr=sum(len(set(neighbors(q))-C1.keys()) for q in Z);assert nr==206
P=deque([[x]]);V={x}
while P:
 a=P.popleft()
 if a[-1]==mark_near:break
 for q in sorted(G[a[-1]]-V):V.add(q);P.append(a+[q])
H={frozenset(map(tuple,(a,b))):(tuple(y),h) for a,b,y,h in D['reexpanded_edges']}
p=[H[frozenset((u,v))] for u,v in zip(a,a[1:])]
assert len(a)==6 and len(set(y for y,h in p))==5 and [h for y,h in p]==[6,6,2,6,6]
assert all({u,v}<=set(neighbors(y))&Z and co(u,y)==co(v,y)==(1,0) for (u,v),(y,h) in zip(zip(a,a[1:]),p))
cap=json.loads(Path('native48_orbit_shell_sixth_near_exact.json').read_text())
first=json.loads(Path('native48_orbit_shell_sixth_near_tail_exact.json').read_text())
eps=Q(first['radial_distortion'][1]);tau=Q(first['angular_tail'][1]);A=bb(1)*improve(1);B=bb(2)*improve(2)
u2=Q(2,3)*B*(2+5*B**2+4*A**2)
assert u2<Q('.002571')
e=u2*tau/2
r=(1-eps)/(1+eps)
low=Q(1,10**((8*len(Y)+2*nr)//2))*Q(1,640**5*20*4**22*2**6)
assert low>Q('1e-1287')
def sign_dec(q,n=32):
 b=10**n;floor=q*b//1
 return [str(Q(floor,b)),str(Q(floor+1,b))]
def base(i):
 x=[tuple(map(Q,cap['bernstein_moments'][f'0,{i+j}'][0])) for j in range(3)]
 c=[Q(comb(22,i)*comb(2,j),comb(24,i+j)) for j in range(3)]
 return [sum(u*v for u,v in zip(c,t)) for t in zip(*x)]
rows={}
for i in range(23):
 v=tuple(map(Q,cap['bernstein_moments'][f'2,{i}'][2]));z=base(i)
 cap_upper=max(a/b for a in v for b in z)
 upper=((cap_upper*(1+tau)+e)/r**2+e)/(1-tau)
 assert upper>low
 rows[str(i)]={'lower_strict':'1e-1287','upper_out':sign_dec(upper)[1]}
assert max(Q(q['upper_out']) for q in rows.values())<Q('5.4e-11')
from hashlib import sha256
paths=['native48_orbit_shell_sixth_near_exact.json','native48_orbit_shell_sixth_near_tail_exact.json','native48_orbit_shell_sixth_remainder_geom_125.json']
J=dict(scope='69 original, all e0, one F7 excised, normalized quadrupole second-source, not k derivative',C1=len(Y),direct_terms=nr,path=a,path_C1=p,two_negative_unary_edges=bad,score_bound=sign_dec(u2),all_lower_strict='1e-1287',rows=rows,source_hashes={p:sha256(Path(p).read_bytes()).hexdigest() for p in paths})
Path('native48_orbit_shell_sixth_near_quad_exact.json').write_text(json.dumps(J,indent=2)+'\n')
print('all 23 strict; middle upper', float(Q(rows['12']['upper_out'])), 'all upper', max(float(Q(q['upper_out'])) for q in rows.values()), 'tiny lower',J['all_lower_strict'])
