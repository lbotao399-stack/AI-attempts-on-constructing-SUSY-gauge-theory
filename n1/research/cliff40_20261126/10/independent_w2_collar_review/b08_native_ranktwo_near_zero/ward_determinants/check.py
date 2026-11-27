import argparse,ast,hashlib,json
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations
a=argparse.ArgumentParser()
for k in ('field','certificate','epsilon'):a.add_argument('--'+k,type=Path,required=True)
a.add_argument('--native-dir',type=Path,required=True);a=a.parse_args()
def r(k):return json.loads(getattr(a,k).read_bytes())
f=r('field'); z=r('certificate'); d=r('epsilon')
def mul(a,b):
 w,x,y,z=a;W,X,Y,Z=b
 return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y+y*W+z*X-x*Z,w*Z+z*W+x*Y-y*X)
def inv(a):return a[0],-a[1],-a[2],-a[3]
dat={k:{ast.literal_eval(e):tuple(map(Q,v)) for e,v in f[k].items()} for k in ('indexed_base','indexed_perturbed')}
pts=list(product(range(2),repeat=4)); index={x:i for i,x in enumerate(pts)}
def shift(x,mu,s):
    n=list(pts[x]);n[mu]=(n[mu]+s)%2
    return index[tuple(n)]
def clover(q,x,mu,nu):
    st=[(mu,1),(nu,1),(mu,-1),(nu,-1)]
    v=[Q(0)]*3
    for j in range(4):
        S=(Q(1),Q(0),Q(0),Q(0)); y=x
        for k,s in st[j:]+st[:j]:
            if s==1:S=mul(S,q[y,k]);y=shift(y,k,1)
            else:y=shift(y,k,-1);S=mul(S,inv(q[y,k]))
        assert y==x
        for k in range(3):v[k]+=S[k+1]/2
    return v
W=[clover(dat['indexed_base'],0,mu,nu) for mu,nu in combinations(range(1,4),2)]
Wp=[clover(dat['indexed_perturbed'],0,mu,nu) for mu,nu in combinations(range(1,4),2)]
assert all(q[0]==q[1]==0 for q in W)
B2=sum(q[2]**2 for q in W)
pins={
'field':'15e090c165278ac72f795782d407a59e6a5e5efd8054828549b2a61b82e55190',
'certificate':'5ca5a538b4ca21a8db1e7262ebf011ab01abbd7ab4ea07a3c214ee876392919c',
'epsilon':'348c25d6e57eb1fe42a8bb3d84b5e84f1088968e946f77f86cfcb02171bf7c59'}
assert all(hashlib.sha256(getattr(a,k).read_bytes()).hexdigest()==pins[k] for k in pins)
eps=Q(f['epsilon']); assert eps==Q(1,2**40)==Q(d['epsilon'])
assert d['rank_defect_each']==2 and d['pf_root_order_each']==1
assert Wp==W and B2>Q(1,4)
assert z['half_abs_chirality_floor']=='1/1500' and z['B_fro_scaled_upper']=='1/4000'
hlo=Q(1,1500)-8000*eps; blo=Q(1,4000)+8000*eps
assert blo/hlo<Q(2,5)
r=Q(2,5)**2
dominant_w=1/((1+r)*(1+100*eps)**2)
# Actual native zero-momentum full-chi sink B-source coefficient.
sites=[i for i in range(16) if pts[i][0]==0]
S=[[sum(clover(dat['indexed_base'],i,mu,nu)[k] for i in sites) for k in range(3)] for mu,nu in combinations(range(4),2)]
assert all(x[0]==x[1]==0 for x in S)
M=[x[2] for x in S[3:]]
E=[-S[2][2],S[1][2],-S[0][2]] # gamma01*G5=-gamma23, gamma02*G5=gamma13, gamma03*G5=-gamma12
src=[x[2] for x in W]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
a_plus=dot([x+y for x,y in zip(M,E)],src)
a_minus=dot([x-y for x,y in zip(M,E)],src)
assert Q(3,2)<a_plus<Q(8,5) and Q(14,5)<a_minus<3
signed_weight_min=min(Q(3,2)-r*3,Q(14,5)-r*Q(8,5))*dominant_w
### Quotient proof: 27 sites/cell colour spin amplitude pair 1/36^2, AP sign is −.
chi_nominal=signed_weight_min/48
da=1200*eps; ds=36288*eps
err=144*da+ds/3+da*ds
assert chi_nominal-err>Q(17,1000)
# Smaller separated B/B coefficient: preserve source and sink exactly on period-2 chart.
mag_nominal=Q(7,10)/((1+100*eps)**2)*Q(1,4)/36**2
mag_err=2*da/9+da**2
assert mag_nominal-mag_err>Q(1,10000)
# Exact spin/Ward rows of the actual native source, pinned input.
import sys,types
for name,sha in {
'hermitian.py':'3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013',
'wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e',
'ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'}.items():
    b=(a.native_dir/name).read_bytes(); assert hashlib.sha256(b).hexdigest()==sha
    k=name[:-3]; m=types.ModuleType(k); sys.modules[k]=m;exec(compile(b,k,'exec'),m.__dict__)
import ward_sample as w
Z=(Q(0),Q(0))
def ad(a,b):return (a[0]+b[0],a[1]+b[1])
def cm(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sc(a,c):return a[0]*c,a[1]*c
def vsm(items):
    t=Z
    for a in items:t=ad(t,a)
    return t
def conj(a):return a[0],-a[1]
def adj(a):return [[conj(y) for y in x] for x in zip(*a)]
def mm(a,b):return [[vsm(cm(x,y) for x,y in zip(u,v)) for v in zip(*b)] for u in a]
def msum(ms):return [[vsm(x) for x in zip(*rs)] for rs in zip(*ms)]
def mf(a,c):return [[sc(x,c) for x in row] for row in a]
def block(x):return [[(Q(float(v.real)),Q(float(v.imag))) for v in row] for row in x]
def diag(x):return [[(x if i==j else Q(0),Q(0)) for j in range(4)] for i in range(4)]
Id=diag(Q(1)); g0=block(w.GAMMA[0]); G=block(w.G5)
bv=[block(x) for x in w.BIVECTOR]; gam=[block(x) for x in w.GAMMA[1:]]
assert mm(bv[0],G)==mf(bv[5],-1) and mm(bv[1],G)==bv[4] and mm(bv[2],G)==mf(bv[3],-1)
def rows(t):
    ids=[i for i in range(16) if pts[i][0]==t]
    S=[[sum(clover(dat['indexed_base'],i,mu,nu)[k] for i in ids) for k in range(3)] for mu,nu in combinations(range(4),2)]
    assert all(x[0]==x[1]==0 for x in S)
    return [x[2] for x in S]
ev=rows(0); od=rows(1)
lin=lambda c,M:msum([mf(x,y) for x,y in zip(M,c)])
Sb=lin([x[2] for x in W],bv[3:])
Lc=lin(ev,bv); Lt=lin(od[:3],gam); Ls=mm(lin(od,bv),g0)
def projected(A,B):
    C=mm(G,mm(adj(Sb),mm(B,A)))
    return mf(msum([C,adj(C)]),Q(1,2))
M=[[projected(A,B) for B in (Id,g0)] for A in (Lc,Lt,Ls)]
for i in range(3):
    for j in range(2):
        even=(i==0)==(j==0)
        assert mm(G,mm(M[i][j],G))==mf(M[i][j],1 if even else -1)
def square_norm(A):
    B=mm(A,A); r=B[0][0][0]
    assert B==diag(r) and r>=0
    return r
assert square_norm(M[0][1])<4 and square_norm(M[1][0])<Q(71,500)**2
assert square_norm(M[2][0])<Q(33,10)**2
tau=M[1][1][0][0][0]; assert M[1][1]==diag(tau) and -Q(71,500)<tau<-Q(7,50)
# Chirality sharper than source-only certificate; sqrt(1−(19/50)^2)>9/10.
assert blo/hlo<Q(19,50) and 1-Q(19,50)**2>Q(9,10)**2
# large diag >= |h|+sqrt(h^2−b^2), so minor/major norm ratio <(19/50)/(19/10)=1/5.
q=Q(1,5); q2=q*q
wmin=1/((1+q2)*(1+100*eps)**2)
# All native slab projections share AP factor -1/48, errors from direct native rows bounded by err.
c1=min(Q(3,2)-3*q2,Q(14,5)-Q(8,5)*q2)*wmin/48-err
t2=Q(7,50)/(48*(1+100*eps)**2)-err
cross_scale=2*q/(1+q2)
c2=2*cross_scale/48+err
t1=Q(71,500)*cross_scale/48+err
assert c1>Q(27,1000) and t2>Q(28,10000) and c2<Q(17,1000) and t1<Q(12,10000)
floor=4*(c1*t2-c2*t1)
assert floor>Q(1,5000)
print(json.dumps(dict(status='PASS',scope='literal native magnetic source only; fixed U at both already certified split roots, no solve',
  original_formula={'D':'c1*tau2-c2*tau1','B':'s2*tau1-s1*tau2'},
  AP_central_derivative_factor=-1,offdiag=('c2,tau1,s1'),diag=('c1,tau2,s2'),
  native_tau2_value_cartan=float(tau),C2_and_T1_bound=[2,0.142],minor_to_major_chiral_norm_strict_upper='1/5',
  denominator_abs_over_kappa_squared_floor='1/5000',actual_directed_floor_rounded=float(floor),
  numerator_pure_chiral_nominal_zero=True,numerator_finite_pair_sign='UNKNOWN: orientation-sensitive cross residue',pins=pins),indent=2))

