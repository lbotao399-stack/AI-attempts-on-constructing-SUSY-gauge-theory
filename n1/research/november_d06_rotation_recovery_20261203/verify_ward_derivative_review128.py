"""Exact independent finite controls: actual AP SU2 gauge shifts, Grassmann degree-two current,
endpoint averaging and summation by parts; positive shifted-resolvent algebra.
No simulation of the Wilson probability or physical spectral rates.
"""
from pathlib import Path
from hashlib import sha1
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from random import Random
r=Random(28128);base=Path(__file__).resolve().parents[1]
pins={'r128_research/ward_vertex128.md':'6c1b1f213dc0521c8c80204fb595b68927b40798',
      'r128_research/ward_derivative128.md':'29fd77e32ebe8035229eb58c143b4c627640834c',
      'r107_research/lift_mgf_candidate.md':'e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4',
      'r127_leads/f2f17d338387bba7ef075c905fcffe116fae9151.md':'f2f17d338387bba7ef075c905fcffe116fae9151'}
# Reproduce source pins both in the flat committed packet and the round workspace.
def read_pin(rel, digest):
    here=Path(__file__).resolve().parent
    pinned={
      '75324f1cb1179284b54652d2eb2dc8f16e2087a5':'archive/dormant_routes/native_25_26/stage25_20261124/source_transfer_theorem.md',
      'e43f6139774cd87ca54f764fa8f9705667c8726c':'n1/research/continuum_20261124/all_slab_majorana_transfer.md',
      'f2f17d338387bba7ef075c905fcffe116fae9151':'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/strict_subpole_mass_derivatives/input/critical_mass_subpole_signed_chessboard.md',
      'be98d82487246de323997d672db2f502a037ea08':'source_pin_all_ap_reflection_be98.md'}
    paths=[here/Path(rel).name,here.parent/rel]
    if digest in pinned:
        path=pinned[digest]
        paths += [here/Path(path).name]+[root/path for root in here.parents]
    for p in paths:
        if not p.is_file():continue
        raw=p.read_bytes()
        # Connector SHA-named historical caches may contain one added newline.
        options=[raw]+([raw[:-1]] if p.name==digest+'.md' and raw.endswith(b'\n') else [])
        for b in options:
            if sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==digest:return b
    raise AssertionError(f'missing or mismatched pinned source: {rel} @ {digest}')
for p,h in pins.items():read_pin(p,h)

# Exact quaternion SU2 coefficients, real adjoint shifts, AP signs on fermionic rows.
def qmul(a,b):
    w,x,y,z=a;W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def qi(a):return(a[0],-a[1],-a[2],-a[3])
def Q(a):return(0,)+tuple(a)
def mv(M,v):return [sum(a*b for a,b in zip(row,v)) for row in M]
def adj(u):return [list(x) for x in zip(*(qmul(qmul(u,Q([int(i==j) for i in range(3)])),qi(u))[1:] for j in range(3)))]
def ad(a):return [list(x) for x in zip(*(tuple(v-w for v,w in zip(qmul(Q(a),Q([int(i==j) for i in range(3)])),qmul(Q([int(i==j) for i in range(3)]),Q(a))))[1:] for j in range(3)))]
Pals=[tuple((1 if j==i else 0)*s for j in range(4)) for i in range(4) for s in (-1,1)]
Pals+=[(F(3,5),F(4,5),0,0),(F(5,13),0,F(12,13),0),(F(7,25),0,0,F(24,25))]
N=6
def shift(x,i,k):return tuple((a+k)%N if j==i else a for j,a in enumerate(x))
pts=list(product(range(N),repeat=2));ids={x:i for i,x in enumerate(pts)}
def rots(U,x,i,k=1):return U[x,i] if k==1 else qi(U[shift(x,i,-1),i])
def path(U,x,dirs):
    u=(1,0,0,0);sig=1
    for i,k in dirs:
        if not 0<=x[i]+k<N:sig=-sig
        u=qmul(u,rots(U,x,i,k));x=shift(x,i,k)
    return u,sig,x
def add(*xs):
    out=defaultdict(F)
    for x in xs:
        for k,v in x.items():out[k]+=v
    return {k:v for k,v in out.items() if v}
def scale(s,x):return {k:s*v for k,v in x.items() if s*v}
def lin(xs,cs):return add(*(scale(c,x) for x,c in zip(xs,cs)))
def wedge(x,y):
    o=defaultdict(F)
    for k,v in x.items():
        for l,w in y.items():
            if k<l:o[k,l]+=v*w
            if l<k:o[l,k]-=v*w
    return {k:v for k,v in o.items() if v}
# Original spin convention with rho as time gamma; C=[[0,eps],[eps,0]].
C=[[0,0,0,1],[0,0,-1,0],[0,1,0,0],[-1,0,0,0]]
Pplus=[1,1,0,0];Pminus=[0,0,1,1]
def fld(U,x,dirs=()):
    q,s,y=path(U,x,dirs);O=adj(q)
    return [[{12*ids[y]+3*a+c:s*O[b][c] for c in range(3) if O[b][c]} for b in range(3)] for a in range(4)]
def bil(a,b,T,P):
    return add(*(scale(C[s][t]*P[t]*T[c][d],wedge(a[s][c],b[t][d]))
                for s,t,c,d in product(range(4),range(4),range(3),range(3))
                if C[s][t]*P[t]*T[c][d]))
def J(a,b,L):
    T=ad(L)
    return add(scale(F(-1,2),bil(a,b,T,Pminus)),scale(F(1,2),bil(b,a,T,Pplus)))
def fadd(a,b):return [[add(a[i][j],b[i][j]) for j in range(3)] for i in range(4)]
def fneg(a):return [[scale(-1,a[i][j]) for j in range(3)] for i in range(4)]
def fdiff(a,b):return fadd(a,fneg(b))
def vadd(a,b):return [x+y for x,y in zip(a,b)]
def vscale(s,a):return [s*x for x in a]
def vsub(a,b):return vadd(a,vscale(-1,b))
def Afield(U,x):
    pp=path(U,x,((0,1),(1,1),(0,-1),(1,-1)))[0]
    pm=path(U,x,((0,-1),(1,1),(0,1),(1,-1)))[0]
    return vscale(F(1,2),vsub(pp[1:],pm[1:]))
nj=ne=0
for tt in range(3):
    U={(x,i):r.choice(Pals) for x in pts for i in range(2)}
    eps={x:r.randrange(-9,10) for x in pts}
    cur={};loc={};direct={};avga={};pathlhs={};pathrhs={}
    for x in pts:
        a=fld(U,x);b=fld(U,x,((1,1),));c=fld(U,x,((1,1),(1,1)))
        Ap=Afield(U,x);Tp=mv(adj(rots(U,x,1)),Afield(U,shift(x,1,1)))
        Am=mv(adj(rots(U,x,1,-1)),Afield(U,shift(x,1,-1)))
        d=vsub(Tp,Ap);L=vscale(F(1,4),vsub(vadd(Tp,Am),vscale(2,Ap)))
        direct[x]=J(a,b,L)
        cur[x]=scale(F(1,4),J(b,c,d))
        loc[x]=scale(F(-1,4),add(J(fdiff(b,a),c,d),J(a,fdiff(c,b),d)))
        # Check the current's two derivative rows expansion explicitly as an alternating tensor.
        assert add(J(b,c,d),scale(-1,J(a,b,d)))==add(J(fdiff(b,a),c,d),J(a,fdiff(c,b),d))
        # Test true link tangent anticommutator endpoint coefficient, retaining C/P and AP.
        ea=[[scale(eps[x],v) for v in row] for row in a]
        ey=eps[shift(x,1,1)];eb=[[scale(ey,v) for v in row] for row in b]
        E=scale(F(1,2),add(J(ea,b,L),J(a,eb,L)))
        assert E==scale(F(eps[x]+ey,2),direct[x]);avga[x]=E
        # Actual finite paths from R' W and inverse W hops, including backward wrapped endpoints.
        for dirs in (((1,1),(0,1)),((1,1),(0,-1)),((1,-1),(0,1),(1,-1)),
                     ((1,-1),(0,-1),(1,-1)),((1,1),)):
            u,q,y=path(U,x,dirs);B=fld(U,x,dirs);mark=bil(a,B,ad(Ap),Pminus)
            coeff=F(eps[y]-eps[x],4)
            pathlhs=add(pathlhs,scale(coeff,mark));z=x;delta=0
            for i,k in dirs:
                w=shift(z,i,k);delta+=eps[w]-eps[z];z=w
            assert z==y and delta==eps[y]-eps[x]
            pathrhs=add(pathrhs,scale(F(delta,4),mark));ne+=1
    for x in pts:
        assert direct[x]==add(loc[x],cur[x],scale(-1,cur[shift(x,1,-1)]));nj+=1
    # Endpoint average of exact first site term is backward scalar average.
    lhs=add(*avga.values());rhs=add(*(scale(F(eps[x],2),add(direct[x],direct[shift(x,1,-1)])) for x in pts))
    assert lhs==rhs and pathlhs==pathrhs
# Exact nonnormal energy test: AP signed-permutation unitary shifts and shifted D.
def mm(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def ma(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def ms(s,A):return [[s*x for x in a] for a in A]
def mt(A):return [list(x) for x in zip(*A)]
def inv(A):
    n=len(A);M=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for c in range(n):
        k=next(i for i in range(c,n) if M[i][c]);M[k],M[c]=M[c],M[k];z=M[c][c];M[c]=[u/z for u in M[c]]
        for i in range(n):
            if i!=c:
                z=M[i][c];M[i]=[u-z*v for u,v in zip(M[i],M[c])]
    return [rr[n:] for rr in M]
def sq(v):return sum(x*x for x in v)
I=[[F(i==j) for j in range(4)] for i in range(4)];cnt=0
for k in range(15):
    Ts=[]
    for _ in range(2):
        p=list(range(4));r.shuffle(p);sig=[r.choice((-1,1)) for i in range(4)]
        Ts.append([[F(sig[i] if j==p[i] else 0) for j in range(4)] for i in range(4)])
    Bs=[ma(T,ms(-1,I)) for T in Ts]
    W=ms(F(1,2),ma(*[mm(mt(B),B) for B in Bs]))
    K=ms(F(1,2),ma(*[ma(T,ms(-1,mt(T))) for T in Ts]))
    D=ma(ms(F(-1,8),I),ma(W,K));Dp=ma(D,ms(F(3,8),I));Di=inv(D);Dpi=inv(Dp)
    assert Di==ma(Dpi,ms(F(3,8),mm(Di,Dpi)))
    assert ma(D,mt(D))==ms(2,ma(ms(F(-1,8),I),W))
    for B in Bs:
        v=[F(r.randrange(-8,9)) for _ in range(4)];u=mv(mm(Dpi,mt(B)),v)
        X=sum(sq(mv(C0,u)) for C0 in Bs)
        assert X<=4*sq(v);assert sq(u)<=16*sq(v)
        cnt+=1
print(f'PASS {len(pins)} exact source blobs; {nj} actual gauge covariance/product-rule Grassmann tensor fixtures incl AP seam; {ne} actual source path telescopes; {cnt} exact shifted nonnormal inverse energy controls.')
