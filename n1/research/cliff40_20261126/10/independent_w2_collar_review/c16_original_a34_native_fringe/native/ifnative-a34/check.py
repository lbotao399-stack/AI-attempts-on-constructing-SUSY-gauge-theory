from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations
import json
map_path=Path('ifnative-separator/check.py')
s=map_path.read_text();exec(s[:s.index('# third cut vertex')])
from fractions import Fraction as Q
leftcore=NEW-P
extra=CA-leftcore
parts=sorted(comps(extra),key=len)
assert sorted(map(len,parts))==[1,1,1,13]
caps={x for f,x,S in effective}
uncapped={(6,3,4,2),(6,3,8,2),(8,3,8,2)}
peeled=caps|uncapped;mid=extra-peeled
assert len(extra)==16 and len(peeled)==9 and len(mid)==7
facA={tuple(f):set(s)for f,s,m in groups['A']}
assert not any(f&peeled and len(f&peeled)!=1 for f in facA.values())
# Ensure the two real A34 source factors remain assigned to the core.
assert {f for f,s,m in groups['A'] if m}=={('even',(5,3,4,4)),('even',(5,3,6,4))}
def data(x):
 F=[f for f,S in facA.items()if x in S];pr=[f for f in F if f[0]=='bond'];ev=[f[1]for f in F if f[0]=='even']
 assert len(F)==8
 assert all(facA[f]=={x} and co(*f[1])==(1,0)for f in pr)
 dst={}
 for y in ev:
  z=set(nb(y))&A0
  assert z==facA['even',y] and all(co(y,u)==(1,0)for u in z)
  b,d,e=mm([co(y,u)for u in nb(y)if u not in z])
  assert not d and not e
  dst[y]=(b,sorted(z-{x}))
 return len(pr),dst
profiles={x:data(x)for x in peeled}
for x in uncapped:
 k,prof=profiles[x];assert k==4 and sorted(b for b,z in prof.values())==[6,6,7,7]
# Load only exact rational cap arithmetic (no prior output or boundaries aliased).
capfile=Path('ifleft-right-portal-supplier/check.py')
src=capfile.read_text()
ns={'Q':Q,'a':a,'d':d,'m':m,'scalar':scalar,'f':__import__('math').factorial}
exec(src[src.index('D=5;'):src.index('def portal(')],ns)
ns.update(rho=Q(1,25000),h=Q(1,25000)**2/2,mom={})
exec('u=1-h*V[0];w=[rho*a for a in V[1:]]',ns)
Pc=ns['P'];h=ns['h'];u=ns['u'];tc=ns['V'][0];ws=ns['w'];fact=ns['f']
def cap(profile,args):
 k,ev=profile
 endpoints={x for b,z in ev.values()for x in z};assert set(args)==endpoints
 assert all(sum(y*y for y in x)==1 for x in args.values())
 t=(-k*h)*tc
 p=Pc(0)
 for j in range(5,-1,-1):p=p*t+Q(1,fact(j))
 p.e+=Q(2,fact(6))*(k*h)**6
 jet=[p,p*k*u,Pc(0),Pc(0)]
 for y,(b,contacts) in sorted(ev.items()):
  A=[sum(args[j][i]for j in contacts)+(b if i==0 else 0) for i in range(4)]
  g0=1+sum(q*q for q in A)+2*A[0];assert 0<=g0<=64
  delta=-2*A[0]*h*tc+sum(2*q*w for q,w in zip(A[1:],ws))
  F0=ns['Fpoly'](g0,delta,0)
  g=g0+delta
  F1=ns['Fpoly'](g0,delta,1)
  jet=ns['jd'](jet,(F0,2*g*F1,Pc(0),Pc(0)))
 return tuple(map(ns['avg'],jet))
def rat(x,n=12):
 def top(a):return Q(-(-a.numerator*10**n//a.denominator),10**n)
 return [str(-top(-x[0])),str(top(x[1]))]
R=[(Q(3,5),Q(4,5),0,0),(Q(5,13),0,Q(12,13),0),(Q(9,41),0,0,Q(40,41))]
resp=[]
for x in sorted(caps):
 k,prof=profiles[x];edges=sorted({w for b,z in prof.values()for w in z})
 H={q:R[i]for i,q in enumerate(edges)}
 J=cap(profiles[x],H)
 assert J[0][0]>0 and J[1][0]>0
 # exact zero after accounting for directed truncation of norm-zero polynomial
 assert J[2]==J[3]==(0,0)
 resp.append(dict(odd=x,boundary=[[i,list(map(str,t))]for i,t in H.items()],scaled_raw=[rat(v)for v in J],B=rat(d(J[1],J[0])),removed_exp_scale=k))
import sys
if len(sys.argv)==2:
 r=json.loads(sys.argv[1]);x=tuple(r['odd'])
 assert x in caps and set(r)=={'odd','boundary'}
 v={tuple(q):tuple(map(Q,t))for q,t in r['boundary']}
 assert len(v)==len(r['boundary'])
 J=cap(profiles[x],v)
 print(json.dumps(dict(odd=x,native_unit_scale=f'exp({profiles[x][0]}) times Haar cap mass',scaled_raw=[rat(u)for u in J]),indent=2))
 sys.exit(0)
assert len(sys.argv)==1
third=(9,4,7,3);b1=(9,3,6,3);b2=(9,4,5,3);sep=(9,3,8,3)
ctx={b1:R[0],b2:R[2],sep:R[1]}
orth=cap(profiles[third],ctx);ctx[b2]=(R[2][0],R[2][3],0,0)
aligned=cap(profiles[third],ctx)
angratio=d(aligned[0],orth[0]);assert angratio[0]>1
# Fixed hats A34 owner partition. Every removed factor has unique owner.
def manifest(what):return sorted([(f,sorted(T))for f,T in facA.items() if what(T)])
ledger=dict(nine=manifest(lambda T:bool(T&peeled)),G7_local=manifest(lambda T:bool(T&mid) and not T&peeled),core18=manifest(lambda T:not T&extra))
assert [len(ledger[e])for e in ledger]==[72,42,118]
gf=set()
for x in peeled:
 _,p0=profiles[x];T={n for _,N in p0.values()for n in N}
 if T&mid:gf|=T-mid
assert gf=={(5,3,4,3),(5,3,6,3),(5,3,8,3),(9,3,4,3),(9,3,6,3),(9,3,8,3)}
# Pure 7-odd backbone (all boundary values fixed for this width test).
def score(perm):
 D={x:adj[x]&mid for x in mid};w=0;d=[]
 for x in perm:
  A=D[x];w=max(w,len(A));d.append(len(A))
  for y in A:D[y]=(D[y]|A)-{x,y}
  del D[x]
 return w,d
w,ds,order=min((*score(p),p)for p in permutations(sorted(mid)))
assert w<=3
roster={str(x):dict(primitive=k,evens={str(y):z for y,z in v.items()})for x,(k,v) in profiles.items()}
out=dict(scope='native A34 exact nine fringe replacements: six cap plus three full Haar, seven interacting backbone odds and eighteen left core retained',full_factor_ownership=ledger,backbone_joint_frontier=sorted(gf),true_h5_pair_aligned_over_orthogonal=rat(angratio),extra_components=[sorted(v) for v in parts],peel_factor_roster=roster,cap_fixtures=resp,full_Haar_supplier_unchanged_for_three=sorted(uncapped),backbone=sorted(mid),internal_backbone_width_with_boundary_fixed=w,backbone_elimination_order=order,backbone_elimination_degrees=ds,complete_A34_joint_raw=False,sha={str(f.relative_to(Path.cwd())if f.is_absolute()else f):sha256(f.read_bytes()).hexdigest()for f in [Path(__file__),capfile,map_path,Path('ifnative-separator/receipt.json'),Path('ifleft-left-portal-supplier/solve.cpp')]})
print(json.dumps(out,indent=2))
