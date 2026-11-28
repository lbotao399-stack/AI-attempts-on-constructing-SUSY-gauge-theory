from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial,prod,isqrt
from hashlib import sha256 as H
import json,csv
p=Path('native48_orbit_shell_sixth_halves.py').read_text();exec(p[p.index('def bb('):p.index('def angular(')])
nearbank=json.load(open('native48_orbit_shell_sixth_near_exact.json'))
assert nearbank['x']==[1,7,4,3] and nearbank['active_actual']==43
assert nearbank['deleted_true_C1']==[1,7,4,4]
# Original geometries and exact shortened physical split.
for N in (125,131):
 D=json.load(open(f'native48_orbit_shell_sixth_remainder_geom_{N}.json'))
 assert len(D['actual_independent_26_leftover'])==26 and len(D['physical_new_C1'])==82
 x,y=D['clean_restricted_pipes'];assert len(x)==len(y)==7 and x[2]==nearbank['x'] and x[-1] in D['old_contact'] and y[-1] in D['old_contact']
 a=Path(f'native48_orbit_shell_sixth_remainder_input_{N}.txt')
 b=Path(f'native48_orbit_shell_sixth_near_tail_input_{N}.txt')
 z=a.read_text().splitlines()
 assert H(a.read_bytes()).hexdigest()==D['input'] and len(z)==N+11
 assert b.read_text().splitlines()==z[:N+1]+z[N+3:]
 R=[tuple(map(Q,r[1:4])) for r in csv.reader(open(f'near-tail{N}.csv'))]
 assert len(R)==2
 assert 0<R[0][0]<Q('3.918e-10') and 0<R[1][0]<Q('2.349e-12')
 # Exact tail for finite Taylor bounds is already per-factor verified by original RE69;
 # allowance 2e-12 covers <=35 factors of relative pad 2e-16 plus mixed refloating.
# Native phase reproduction for score envelope. k=1, derivative at s=0.
exec(Path('native48_orbit_shell_sixth_4ax_data.py').read_text().split('n=int(sys.argv')[0])
from hashlib import sha256 as H
P=sorted([(v,G[v],U[v]) for v in mts if mts[v]])
assert [v for v,g,u in P]==[(5,4,3,3),(5,6,3,3)]
assert [g[1] for v,g,u in P]==[2,1]
assert [[(h,d,e,b) for h,d,e,b in u if d] for v,g,u in P]==[[(7,-1,3,1)],[(7,-1,1,1)]]
A=bb(1)*improve(1);B=bb(2)*improve(2)
sources=[]
for v,g,u in P:
 path=[v]
 while parent[path[-1]] is not None:path.append(parent[path[-1]])
 assert path[-1]==(5,7,4,3)
 assert all(E[tuple(sorted((x,y)))][1]==6 for x,y in zip(path,path[1:]))
 sources.append((g[1],len(path)-1))
assert sources==[(2,3),(1,1)]
mark=sum(w*A**d for w,d in sources)
assert mark<Q('.088104')
tau=3*A**10+5*B**10+14*bb(3)**10
assert tau<Q('7.279212e-11')
r=(1+Q('3.918e-10')+Q('2e-12'))*(1+Q('2.349e-12')+Q('2e-12'))-1
# The pair angular multiplier is bounded relative to *its own radial* expectation.
# Map each numerator around reference p=S*/Z* by bounding radial contact positive,
# then angle changes by mark/2 times its base. Denominator allowed its own tail.
a=(1-r)/(1+r);b=1/a;e=mark*tau/2
def ratio(x,y):
 assert y[0]>0
 q=[p/v for p in x for v in y]
 return min(q),max(q)
def I(l,j,k=0):return tuple(map(Q,nearbank['bernstein_moments'][f'{l},{j}'][k]))
def report(x,n=24):
 k=10**n
 return [str(Q(x[0]*k//1,k)),str(Q(-(-x[1]*k//1),k))]
rows={}
for j in range(24):
 z=tuple(Q(24-j,24)*p+Q(j+1,24)*q for p,q in zip(I(0,j),I(0,j+1)))
 P=ratio(I(1,j,1),z)
 # radial normalized ratio y_j in [a*p,b*p] for nonnegative p.
 # |s_j - y_j|<= (e+tau*y_j)/(1-tau), or sharper analog split.
 # Multiplying S_obs=Z_obs*q: unknown z-perturbation in [-tau,tau].
 L=max(0,(P[0]-tau*abs(P[0])-e)/b); U=max(0,(P[1]+tau*abs(P[1])+e)/a)
 N=ratio((a*L-e,b*U+e),(1-tau,1+tau))
 rows[str(j)]={'old_same_degree':report(P),'target_69':report(N),'strict_positive':N[0]>0}
 assert N[0]<=N[1]
M=sum(x['strict_positive'] for x in rows.values())
assert rows['12']['strict_positive']
paths=['native48_orbit_shell_sixth_near_exact.json','native48_orbit_shell_sixth_near_tail.cpp','native48_orbit_shell_sixth_near_tail_input_125.txt','native48_orbit_shell_sixth_near_tail_input_131.txt','near-tail125.csv','near-tail131.csv']
J=dict(scope='actual native 69 joint-Haar all-e0 separator anchor; only normalized contact dipole; F7 excised; no k nor detached/80 sign',A1=report((A,A)),A2=report((B,B)),angular_tail=report((tau,tau)),radial_distortion=report((r,r)),score_abs_before_marked_branch=3,score_abs_after_marked_branch=report((mark,mark)),rows=rows,positive=M,sha256={p:H(Path(p).read_bytes()).hexdigest() for p in paths})
Path('native48_orbit_shell_sixth_near_tail_exact.json').write_text(json.dumps(J,indent=2)+'\n')
print('strict positives',M,'of',len(rows),'mid', rows['12'],'tau',float(tau),'radial',float(r))
