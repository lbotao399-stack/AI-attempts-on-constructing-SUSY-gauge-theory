"""R111 finite sign/hash regression: exact native-grid cyclotomic image, rational lock
and original unnormalized clover site source reflection on genuine Q8 subset of SU2.
No Monte Carlo; neither example claims a physical spectral mass value.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
R=Random(111)
# Primitive 48th root and Chebyshev Fourier chars in F_97.
P=97; N=48; w=pow(5,2,P); assert pow(w,24,P)==P-1
iv=lambda x:pow(x%P,-1,P)
cos=lambda j,t: (pow(w,(j*t)%N,P)+pow(w,(-j*t)%N,P))*iv(2)%P
zz=lambda j: (2-2*cos(j,1))%P
Z=list(map(zz,range(9,17))); x,y=zz(1),zz(2); D=3
def interp(z,v):
    return sum(vi*prod((z-h)*iv(k-h)%P for h in Z if h!=k) for k,vi in zip(Z,v))%P
def LK(H):
    return (H[1]-interp(x,[H[j] for j in range(9,17)])-H[2]+interp(y,[H[j] for j in range(9,17)]))%P
def chkclock(q,ep):
    tail=lambda t: ep*(pow(q,t-D,P)+pow(q,N-t-D,P))
    c=[tail(t) if D<=t<=N-D else 0 for t in range(N)]
    for t in range(D):
        c[t]=c[-t%N]=R.randrange(P)
    H={j:sum(c[t]*cos(j,t) for t in range(N))%P for j in (1,2,*range(9,17))}
    for k in range(3):
        kH={j:v*(zz(j)*(1-zz(j)*iv(4)))**k%P for j,v in H.items()}
        if q in (0,1): assert LK(kH)==0; continue
        s=(1-q)**2*iv(q)%P
        def phi(z):return prod((h-z)*iv(s+h)%P for h in Z)*iv(s+z)
        exp=ep*pow(q,-D-1,P)*(1-pow(q,N,P))*(1-q*q)*(phi(x)-phi(y))*(-s*(1+s*iv(4)))**k
        assert LK(kH)==exp%P
used=0
for q in range(P):
    if q and any(((q-1)**2+q*h)%P==0 for h in [x,y,*Z]):continue
    for ep in (-1,1):chkclock(q,ep);used+=1
# Direct ordered real rational proof samples (not F_97 "positivity").
for s in (F(1,30),F(2,9),F(3),F(19)):
    a,b=F(1,30),F(2,19); PZ=list(map(F,[1,2,3,4])); phi=lambda v:prod((h-v)/(s+h) for h in PZ)/(s+v)
    assert phi(a)>phi(b)>0
for _ in range(200):
    k,a,b,v,V,r,T,f,g,h=[F(R.randint(-5,5)) for _ in range(10)]
    assert k*f-(1+k)*g+h==-k*(v-a)+V-k*b+r-v-(T-k*V)+k*(f-a+b)-(1+k)*(g-v+V)+h-r+T
# Actual E14 Eq 19 site clover, common positive normalization suppressed.
# Unit quaternions coded ±1,..,±4 as ±1,±i,±j,±k. Verify all tensor channels.
S=4; pts=list(product(range(S),repeat=4))
def mul(a,b):
    u,v=abs(a),abs(b);sg=1 if a*b>0 else -1
    t=[[1,2,3,4],[2,-1,4,-3],[3,-4,-1,2],[4,3,-2,-1]]
    return sg*t[u-1][v-1]
def inv(a):return a if abs(a)==1 else -a
def shift(x,d):j=abs(d)-1;return tuple((v+(1 if d>0 else -1))%S if i==j else v for i,v in enumerate(x))
U={(x,j):R.choice([1,-1,2,-2,3,-3,4,-4]) for x in pts for j in range(4)}
def edge(U,x,d):return U[x,d-1] if d>0 else inv(U[shift(x,d),-d-1])
def cur(U,x,n,m):
    vec=[0]*3
    if n==m:return vec
    for ds in ((n,m,-n,-m),(m,-n,-m,n),(-n,-m,n,m),(-m,n,m,-n)):
        h=1;q=x
        for d in ds:h=mul(h,edge(U,q,d));q=shift(q,d)
        assert q==x
        if abs(h)>1:vec[abs(h)-2]+=1 if h>0 else -1
    return vec
def tensor(U,x):
    Fs=[[cur(U,x,i+1,j+1) for j in range(4)] for i in range(4)]
    G=[[sum(a*b for t in range(4) for a,b in zip(Fs[i][t],Fs[j][t])) for j in range(4)] for i in range(4)]
    return [[4*G[i][j]-(sum(G[m][m] for m in range(4)) if i==j else 0) for j in range(4)] for i in range(4)]
for ax in range(4):
    ref=lambda p:tuple((-z)%S if j==ax else z for j,z in enumerate(p))
    Ur={(p,j):edge(U,ref(p),-(j+1) if j==ax else j+1) for p in pts for j in range(4)}
    nonzero=False
    for p in pts[:23]:
        A=tensor(Ur,p);B=tensor(U,ref(p))
        for i,j in product(range(4),repeat=2):
            assert A[i][j]==(-1)**((i==ax)+(j==ax))*B[i][j]
            if i!=j and (ax==i or ax==j) and A[i][j]:nonzero=True
    assert nonzero
print(f'PASS: {used} signed 48-period fiber tests × 3 derivative orders; raw singular/static contacts; 200 locks; 1472 actual SU2 clover tensor reflection checks.')
# Half-cell reflection on literal Eq(8),(19),(30) and full OS coefficient.
# Gaussian integers and dyadics represented exactly in IEEE doubles: all arrays
# below have small integer real/imaginary entries after common powers of two.
import numpy as np
eye=np.eye; kron=np.kron
pa=np.array([[0,1],[1,0]]); pb=np.array([[0,-1j],[1j,0]]); pc=np.diag([1,-1])
gm=[kron(pa,eye(2)),kron(pb,eye(2)),kron(pc,pa),kron(pc,pb)]
C=gm[0]@gm[2]; g5=gm[0]@gm[1]@gm[2]@gm[3]
def adj(u):
    # Quaternion conjugation as an SO3 rotation
    return np.column_stack([np.sign(v)*eye(3,dtype=int)[:,abs(v)-2] for k in (2,3,4)
        for v in [mul(mul(u,k),inv(u))]])
def cross(v):
    a,b,c=v;return np.array([[0,-c,b],[c,0,-a],[-b,a,0]])
def sig(p,d):return -1 if (d>0 and p[d-1]==S-1) or (d<0 and p[-d-1]==0) else 1
def add(B,row,col,v):
    key=(row,col);B[key]=B.get(key,0)+v
def eq30(U,p,m,n):
    y=shift(p,m);O=adj(U[p,m-1]);e=sig(p,m)
    pm=(eye(4)-gm[m-1])/2; pp=(eye(4)+gm[m-1])/2
    H={(p,y):-e*kron(pm,O),(y,p):e*kron(pp,O.T)}
    F=(np.array(cur(U,p,n,m))-O@np.array(cur(U,y,n,m)))/4
    # actual Lie adjoint of F, where F=(P-P^-1)/8 gives vectors cur/4.
    X=2*cross(F)
    B={(p,y):e*kron(pm,X@O)/4,(y,p):-e*kron(pp,O.T@X)/4}
    for (a,b),val in H.items():
        for d in (n,-n):
            sign=1 if d>0 else -1
            c=shift(b,d);add(B,a,c,val@kron(eye(4),adj(edge(U,b,d)))*sign*sig(b,d)/4)
            c=shift(a,-d);add(B,c,b,kron(eye(4),adj(edge(U,c,d)))@val*sign*sig(c,d)/4)
    return B
def ptr(U,x,n,m):
    q=x;v=1
    for k in (n,m,-n,-m):v=mul(v,edge(U,q,k));q=shift(q,k)
    return 0 if abs(v)!=1 else 2*v
def haar(U,x,n):return sum(ptr(U,x,n,m)+ptr(U,shift(x,-m),n,m) for m in range(1,5) if m!=n)
# Nonabelian-adjoint strengthening: exact binary tetrahedral group (2T),
# tabulated by twice-unit-quaternion components. Its quotient A4 contains
# rotations not equal to their transposes and noncommuting adjoint elements.
Q=list(product((-1,1),repeat=4))+[tuple(2*sg*int(j==k) for j in range(4)) for k in range(4) for sg in (-1,1)]
ids={q:n for n,q in enumerate(Q)}
I0=ids[(2,0,0,0)]
def rawmul(p,q):
    a,b,c,d=p; A,B,C,D=q
    v=(a*A-b*B-c*C-d*D,a*B+b*A+c*D-d*C,a*C+c*A+d*B-b*D,a*D+d*A+b*C-c*B)
    assert all(k%2==0 for k in v);return tuple(k//2 for k in v)
tm={(j,k):ids[rawmul(q,r)] for j,q in enumerate(Q) for k,r in enumerate(Q)}
ti={j:ids[(q[0],-q[1],-q[2],-q[3])] for j,q in enumerate(Q)}
def mul(a,b):return tm[a,b]
def inv(a):return ti[a]
def adj(u):
    axes=[ids[q] for q in ((0,2,0,0),(0,0,2,0),(0,0,0,2))]
    return np.array([Q[mul(mul(u,k),inv(u))][1:] for k in axes]).T/2
assert any(np.any(adj(j)!=adj(j).T) for j in range(24))
assert any(np.any(adj(j)@adj(k)!=adj(k)@adj(j)) for j in range(24) for k in range(24))
def loop(U,x,ds):
    h=I0;q=x
    for d in ds:h=mul(h,edge(U,q,d));q=shift(q,d)
    assert q==x;return Q[h]
def cur(U,x,n,m):
    if n==m:return np.zeros(3)
    return sum((np.array(loop(U,x,ds)[1:])/2 for ds in
        ((n,m,-n,-m),(m,-n,-m,n),(-n,-m,n,m),(-m,n,m,-n))),np.zeros(3))
def ptr(U,x,n,m):return loop(U,x,(n,m,-n,-m))[0]
U={(p,j):R.randrange(24) for p in pts for j in range(4)}
ct=0;C12=kron(C,eye(3));zero=np.zeros((12,12))
for ax in range(4):
    flip=lambda p: tuple(((1-c)%S if j==ax else c) for j,c in enumerate(p))
    seam=lambda p: -1 if p[ax]>1 else 1
    Ur={(p,j):edge(U,flip(p),-(j+1) if j==ax else j+1) for p in pts for j in range(4)}
    OS=kron(-C@gm[ax],eye(3));sp=kron(g5@gm[ax],eye(3))
    for m,n in product(range(1,5),repeat=2):
        ep=(-1)**((m==ax+1)+(n==ax+1))
        for p in [(0,0,0,0),(3,3,3,3),(2,3,0,1)]:
            orig=shift(flip(p),-m) if ax+1==m else flip(p)
            if m==n:assert haar(Ur,p,m)==haar(U,orig,m)
            J=eq30(Ur,p,m,n);K=eq30(U,orig,m,n)
            keys=set(J)|{(flip(a),flip(b)) for a,b in K}
            for a,b in keys:
                M=J.get((a,b),zero);W=K.get((flip(a),flip(b)),zero);ss=seam(a)*seam(b)
                assert np.array_equal(sp@M@sp.conj().T,ep*ss*W)
                # Actual Θ reversal on undivided Grassmann coefficient C J (minus
                # from reversing the two Grassmann marks), including all AP signs.
                assert np.array_equal(-OS.T@(C12@M).conj()@OS,ep*ss*C12@W)
                ct+=1
print('PASS: nonabelian-adjoint SU2/2T original (8),(30) half-cell reflection, charge-OS ±all-AP seam at matrix coefficient level,',ct,'blocks.')
