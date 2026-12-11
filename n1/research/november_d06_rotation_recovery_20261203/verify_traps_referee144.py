"""R144 independent actual-source pins and finite necessary fixtures, not continuum."""
from fractions import Fraction as F
from itertools import combinations, product
from hashlib import sha1
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
if len(sys.argv)>1: d=Path(sys.argv[1])
elif (D/"clip_entropy134.md").exists(): d=D
else: d=D.parent/"r143_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203"
pins={"clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
      "hodge141.md":"eea11f616385cf6e5717621754a39960232c3547", "complex_gradient143.md":"7f800f3a6e531b3e7c5bf3d4564c5f501e6cf07f",
      "gauss_ward143.md":"02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4",
      "shell138.md":"6bf754a651082b9ff57b44d850b4f1259549b767",
      "hodge_static142.md":"8c3c379bef44cd5e3f5e801d45583a260f5b7e80"}
for name, expected in pins.items():
    raw=(d/name).read_bytes()
    got=sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    if not expected: assert "B_z includes minus the full Hessian" in raw.decode()
    else: assert got==expected, (name,got)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(x,y): return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
def plus(x,y): return tuple(a+b for a,b in zip(x,y))
def minus(x,y): return tuple(a-b for a,b in zip(x,y))
def times(a,x): return tuple(a*b for b in x)
def adj(q,u):
    a=q[0]; b=q[1:]; return plus(plus(times(a*a-dot(b,b),u),times(2*dot(b,u),b)),times(2*a,cross(b,u)))
def det(M):
    if not M: return F(1)
    return sum((-1)**j*M[0][j]*det([row[:j]+row[j+1:] for row in M[1:]]) for j in range(len(M)))
def minors_nonneg(M):
    return all(det([[M[i][j] for j in s] for i in s])>=0 for k in (1,2,3) for s in combinations(range(3),k))
basis=[tuple(F(i==j) for i in range(3)) for j in range(3)]
qs=[]
for xyz in ((0,0,0),(1,0,0),(0,1,0),(0,0,-1),(1,2,-2),(-2,1,2),(1,1,1),(2,-4,6),(1,3,0)):
    for scale in (1,3):
        v=times(F(1,scale),xyz); r=dot(v,v)
        q=((1-r)/(1+r),)+times(2/(1+r),v)
        assert dot(q,q)==1
        qs.append(q)
n=0
for p,q in product(qs,repeat=2):
    A=tuple(tuple(minus(adj(s,u),u) for u in basis) for s in (p,q))
    G=[[sum(dot(mat[i],mat[j]) for mat in A) for j in range(3)] for i in range(3)]
    b,c=p[1:],q[1:]; B=dot(b,b); C=dot(c,c); area=dot(cross(b,c),cross(b,c))
    assert G==[[4*((B+C)*(i==j)-b[i]*b[j]-c[i]*c[j]) for j in range(3)] for i in range(3)]
    loose=4*area/(B+C) if B+C else F(0)
    assert minors_nonneg([[G[i][j]-loose*(i==j) for j in range(3)] for i in range(3)])
    if B and C:
        assert loose >= 2*min(area/B,area/C)
    n+=1
# Independent rational guards for the two vMF equatorial branches:
# exponent h_n t+Hperp sqrt(1-t^2) <= H when Hperp >= H/2, and
# <= (3/4)H when Hperp <= H/2, |t|<=1/4.
vm=0
for j in range(-20,21):
    r=F(j,20); hn=(1-r*r)/(1+r*r); hp=2*r/(1+r*r)
    for k in range(-8,9):
        s=F(k,65); t=2*s/(1+s*s); c=(1-s*s)/(1+s*s)
        assert abs(t)<=F(1,4) and c>=F(3,4)
        assert hn*t+abs(hp)*c <= (F(3,4) if 2*abs(hp)<=1 else 1)
        vm+=1
# Weighted soft-box differential: d(sqrt(w_b))= -L/2 sqrt(w_b)(df_b-E_w df);
# sum sq = L^2/4 Var_w(df); no per-box multiplicity. Exact including gradients
# with disjoint support or equal/opposite overlap; no uniform-weight assumption.
sm=0
for ns in product((1,2,4),repeat=4):
    w=[F(j,sum(ns)) for j in ns]
    for v in ((0,0,0,0),(4,-1,8,-2),(-2,3,0,0),(1,1,1,1)):
        m=dot(w,v); second=dot(w,[a*a for a in v])
        assert sum(ww*(a-m)**2 for ww,a in zip(w,v))==second-m*m
        assert sum(ww*(a-m)**2 for ww,a in zip(w,v))<=max(a*a for a in v)
        sm+=1
# Check selected projection powers directly including dominant M and sqrt(M) terms.
contact=max(F(4)+F(2)+F(15,32), F(4)+F(2)+F(15,16))+F(1,2)-F(3,2)*(6+F(15,48))
virtual=max(F(4)+F(4)+F(15,32),F(4)+F(2)+F(15,16))+F(1,2)-F(3,2)*(6+F(15,48))
assert contact==F(-65,32) and virtual==F(-1,2)
print(f"{len(pins)} source checks; {n} exact SU(2) adjoint/Gram PSD pairs; {vm} vMF equator branch guards; {sm} weighted soft-box Jacobian identities; beta powers contact {contact}, bare virtual {virtual}.")
