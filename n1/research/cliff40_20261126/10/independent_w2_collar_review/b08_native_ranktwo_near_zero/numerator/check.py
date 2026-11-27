import argparse,ast,hashlib,json
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations
a=argparse.ArgumentParser()
for k in ('field','certificate','epsilon'):a.add_argument('--'+k,type=Path,required=True)
a.add_argument('--native-dir',type=Path,required=True);a.add_argument('--exact-K',type=Path,required=True);a=a.parse_args()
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
# Original already-paid exact K from the replayed Gaussian-dyadic residual.
kraw=a.exact_K.read_bytes()
assert hashlib.sha256(kraw).hexdigest()=='ff6a595fb824c0e2731d9b95267d941cdbb342ba7f5bd67bd77966a4aa59def6'
kdata=json.loads(kraw)
assert kdata['saved_four_rhs_sha']=='defbb01306241ef64c9f463d58f5c10c9d379554b609024ad31b41d3840633dc'
assert kdata['q_pin']==z['q_pin']
assert Q(kdata['exact_K_error'])<Q(1,10**11)
KE=Q(kdata['exact_K_error'])
K=[[tuple(map(Q,y)) for y in row] for row in kdata['exact_K']]
# Orthogonal projections onto exact Gamma-Hermiticity and Kramers equivariance.
J=mm(block(w.GAMMA[0]@w.GAMMA[2]),G)
def mc(A):return [[conj(z) for z in row] for row in A]
K=mf(msum([K,mm(G,mm(adj(K),G))]),Q(1,2))
K=mf(msum([K,mf(mm(J,mm(mc(K),J)),-1)]),Q(1,2))
V=[[(Q(x),Q(0)) for x in row] for row in [[1,0,1,0],[0,1,0,1],[-1,0,1,0],[0,-1,0,1]]]
ch=lambda A:mf(mm(adj(V),mm(A,V)),Q(1,2))
K=ch(K); Kmat=[[ch(x) for x in rr] for rr in M]
A0,D0=K[0][0][0],K[2][2][0]
assert K[1][1]==K[0][0] and K[3][3]==K[2][2] and all(K[i][i][1]==0 for i in range(4))
assert K[0][1]==K[1][0]==K[2][3]==K[3][2]==Z
B0=[row[2:] for row in K[:2]]
assert [row[:2] for row in K[2:]]==mf(adj(B0),-1)
def scalar(A):
    return A[0][0][0]
Id2=[r[:2] for r in Id[:2]]
bsq=scalar(mm(adj(B0),B0))
assert mm(adj(B0),B0)==mf(Id2,bsq) and mm(B0,adj(B0))==mf(Id2,bsq)
def sqrt_bounds(x):
    n=10**26
    q=math.isqrt(x.numerator*n*n//x.denominator)
    lo=Q(q,n); hi=Q(q+1,n)
    assert lo*lo<=x<hi*hi
    return lo,hi
import math
bc=sqrt_bounds(bsq); m=(A0+D0)/2; hh=(A0-D0)/2
assert hh<0
E=KE+8000*eps
bL=max(Q(0),bc[0]-E);bU=bc[1]+E
hL=abs(hh)-E; hU=abs(hh)+E
assert hL>0 and hL*hL>bU*bU
rlo=sqrt_bounds(hL*hL-bU*bU)[0];rhi=sqrt_bounds(hU*hU-bL*bL)[1]
u_boxes=[(m-E-rhi,m+E-rlo),(m-E+rlo,m+E+rhi)]
assert rlo>0 and u_boxes[0][0]>Q(64,1000) and u_boxes[0][1]<Q(652,10000)
assert u_boxes[1][0]>Q(658,10000) and u_boxes[1][1]<Q(67,1000)
def herm_norm(A):return max(sum(abs(v)+abs(w) for v,w in row) for row in A)
def trprod(A,B):return sum(mm(A,B)[i][i][0] for i in range(len(A)))
def make_branch(branch,ub):
    mid=(ub[0]+ub[1])/2
    # Lower-u root: alpha>0,h<0, d dominates. Upper-u root a dominates negative.
    if branch==0:
        nom=D0-mid; sg=1; err_diag=E+(ub[1]-ub[0])/2
        assert nom>err_diag
        T=mf(adj(B0),1/nom)
        W=Id2+T
    else:
        nom=A0-mid; sg=-1;err_diag=E+(ub[1]-ub[0])/2
        assert -nom>err_diag
        T=mf(B0,-1/nom)
        W=T+Id2
    assert sg*nom>0
    min_abs=abs(nom)-err_diag
    dT=E/min_abs+bc[1]*err_diag/(min_abs*abs(nom))
    tw=scalar(mm(adj(T),T))
    assert mm(adj(T),T)==mf(Id2,tw)
    P=mf(mm(W,adj(W)),1/(1+tw))
    assert mm(P,P)==P and trprod(P,Id)==2 and adj(P)==P
    rr=[]
    for row in Kmat:
        boxes=[]
        for A in row:
            val=-trprod(P,A)/48
            # rank<=4 projector difference; Q contamination weights are <=2(100eps)^2.
            rad=herm_norm(A)*(4*dT+2*(100*eps)**2)/48+2*err
            boxes.append((val-rad,val+rad))
        rr.append(boxes)
    return rr,dT
def multiply(a,b):
    z=[x*y for x in a for y in b];return min(z),max(z)
def diff(a,b):return a[0]-b[1],a[1]-b[0]
def ratio(a,b):
    assert not b[0]<=0<=b[1]
    return multiply(a,(1/b[1],1/b[0]))
def box(x):
    import numpy as np
    return [float(np.nextafter(float(x[0]),-np.inf)),float(np.nextafter(float(x[1]),np.inf))]
res=[]
for i,t in enumerate(u_boxes):
    rr,dT=make_branch(i,t)
    (c1,c2),(t1,t2),(s1,s2)=rr
    assert t2[0]>0
    den=diff(multiply(c1,t2),multiply(c2,t1))
    N=diff(multiply(s2,t1),multiply(s1,t2))
    R=diff(multiply(ratio(s2,t2),t1),s1)
    assert N[1]<0 and R[1]<0
    assert den[1]<0 if i==0 else den[0]>0
    res.append(dict(u=box(t),bare_mass=box((-eps**2*t[1],-eps**2*t[0])),
        graph_kramers_projector_error_cap=box((dT,dT))[1],kappa_normalized_atoms=[[box(x) for x in row] for row in rr],
        kappa_squared_normalized_D_cf=box(den),kappa_squared_normalized_B_cf=box(N),
        kappa_normalized_cross_residue=box(R),pointwise_pole_ratio_limit_B_over_D=box(ratio(N,den))))
print(json.dumps(dict(status='PASS',scope='both actual finite epsilon split vacuum roots, raw magnetic fixed-field cofactors only',
    exact_K_artifact_sha256=hashlib.sha256(kraw).hexdigest(),
    raw_K_error_upper=box((KE,KE))[1],scaled_chart_error_upper=box((E,E))[1],
    roots=res,ensemble_Ward='UNKNOWN; this is not the determinant of signed ensemble means'),indent=2))

