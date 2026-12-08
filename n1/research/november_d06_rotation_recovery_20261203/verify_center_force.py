"""Exact controls for finite center conditional pressure and force algebra."""
from fractions import Fraction as F
from itertools import product
from random import Random
from sympy import Matrix, eye, zeros, Symbol, expand, Poly, Rational

rng=Random(822026)
counts=dict(laws=0,parity=0,expectation=0,tilt=0,pressure=0,
            faces=0,cross_faces=0,center=0,rank_ratio=0,
            hessian=0,pairing=0)

def parity(mask,config):
    return -1 if (mask&config).bit_count()%2 else 1

def ht(labs,ts):
    # All exact positive Fourier coefficients, no assumption of independent
    # plaquette characters or interaction labels.
    out={0:F(1)}
    for s,t in zip(labs,ts):
        new=dict(out)
        for k,a in out.items():
            new[k^s]=new.get(k^s,F(0))+t*a
        out=new
    return out

def ef(e): return (e*e-1)/(e*e+1)
def cf(e): return (e+1/e)/2
def sf(e): return (e-1/e)/2

for n in (2,3,4,5,6):
    for _ in range(24):
        N=1<<n
        labs=[rng.randrange(N) for _ in range(2*n+2)]
        es=[F(rng.randrange(2,10),rng.randrange(1,3)) for _ in labs]
        assert min(es)>=1
        co=ht(labs,[ef(e) for e in es])
        weights=[F(1)]*N
        for v in range(N):
            for k,e in zip(labs,es):
                weights[v]*=e if parity(k,v)==1 else 1/e
        Z=sum(weights)
        zcf=F(1)
        for e in es: zcf*=cf(e)
        assert Z==N*zcf*co[0]
        for q in range(N):
            # Character expectation from exact XOR expansion.
            m=sum(w*parity(q,v) for v,w in enumerate(weights))/Z
            assert m==co.get(q,0)/co[0]
            assert 0<=m<=1
            counts['expectation']+=1
            assert sum(parity(q,v) for v in range(N))==(N if q==0 else 0)
            counts['parity']+=1
        # Remove one literal coupling then put it back, with all others
        # arbitrary repeated and empty labels.
        for i,(q,e) in enumerate(zip(labs,es)):
            t=ef(e)
            rest=ht(labs[:i]+labs[i+1:], [ef(a) for a in es[:i]+es[i+1:]])
            m=rest.get(q,0)/rest[0]
            full=co.get(q,0)/co[0]
            assert full==(m+t)/(1+m*t) >= t
            counts['tilt']+=1
            # Increase the literal J=log e by Delta=log d≥0.
            d=F(rng.randrange(2,10),rng.randrange(1,3))
            w1=[w*(d if parity(q,v)==1 else 1/d) for v,w in enumerate(weights)]
            ratio=sum(w1)/Z
            assert ratio==cf(d)+sf(d)*full
            assert cf(e*d)/cf(e)<=ratio<=d
            counts['pressure']+=1
        counts['laws']+=1

# Exact Cartan quaternion rotations in SU(2); a,b stand for real and
# e_3 components. All four corners use sign +/-, not 0/1.
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def inv(x): return x[0],-x[1]
unit=(F(1),F(0))
for N in (4,5):
    sites=list(product(range(N),repeat=4))
    def shift(x,d):
        y=list(x); y[d]=(y[d]+1)%N
        return tuple(y)
    for r in (F(1,13),F(1,7),F(1,4)):
        c=(1-r*r)/(1+r*r); s=2*r/(1+r*r)
        R=(c,s); assert mul(R,inv(R))==unit
        # Arbitrary sparse stencil S on the three-dimensional sheet,
        # opposite edges in direction mu=0 at transverse nu=1 layers 0,1.
        S={z for z in product(range(N),repeat=3) if rng.randrange(3)!=0}
        def link(x,mu,a,b):
            if mu!=0 or (x[0],x[2],x[3]) not in S: return unit
            if x[1]==0: return c,a*s
            if x[1]==1: return c,b*s
            return unit
        def plaq(x,mu,nu,a,b):
            edges=(link(x,mu,a,b),link(shift(x,mu),nu,a,b),
                inv(link(shift(x,nu),mu,a,b)),inv(link(x,nu,a,b)))
            q=unit
            for e in edges: q=mul(q,e)
            return q
        cross=0
        for x in sites:
            for mu in range(4):
                for nu in range(mu+1,4):
                    qp=[plaq(x,mu,nu,a,b) for a,b in ((1,1),(-1,-1),(1,-1),(-1,1))]
                    traces=[q[0] for q in qp]
                    special=mu==0 and nu==1 and x[1]==0 and (x[0],x[2],x[3]) in S
                    if special:
                        assert traces==[1,1,c*c-s*s,c*c-s*s]
                        cross+=1
                    else:
                        assert len(set(traces))==1
                    # Central sign leaves adjoint Cartan rotation identical.
                    q=qp[rng.randrange(4)]
                    qq=(-q[0],-q[1])
                    assert mul(q,q)==mul(qq,qq)
                    counts['center']+=1
                    counts['faces']+=1
        assert cross==len(S)
        counts['cross_faces']+=cross

# Exact rank update, normalized logarithm Hessian and Frobenius pairing.
z=Symbol('z')
for n in (2,3,4,5):
    for _ in range(18):
        M=Matrix(n,n,[rng.randrange(-2,3) for _ in range(n*n)])
        A=M.T*M+eye(n); ai=A.inv(); d=A.det()
        k=1+rng.randrange(min(2,n))
        U=Matrix(n,k,[rng.randrange(-2,3) for _ in range(n*k)])
        V=Matrix(n,k,[rng.randrange(-2,3) for _ in range(n*k)])
        assert (A+U*V.T).det()/d==(eye(k)+V.T*ai*U).det()
        counts['rank_ratio']+=1
        X=Matrix(n,n,[rng.randrange(-2,3) for _ in range(n*n)])
        Y=Matrix(n,n,[rng.randrange(-2,3) for _ in range(n*n)])
        # bivariate-free exact low-order determinant coefficient via row
        # selection: coefficient of z^1 and z^2 in A+zX+z²Y/2.
        d1=0; d2=0
        for i in range(n):
            AA=A.copy(); AA[i,:]=X[i,:]; d1+=AA.det()
            AA=A.copy(); AA[i,:]=Y[i,:]; d2+=AA.det()
            for j in range(i):
                AA=A.copy(); AA[i,:]=X[i,:]; AA[j,:]=X[j,:]; d2+=2*AA.det()
        assert d2/d-(d1/d)**2==(ai*Y-ai*X*ai*X).trace()
        counts['hessian']+=1
        a=list(X); b=list(Y.T)
        ab=sum(x*y for x,y in zip(a,b))
        assert ab==(X*Y).trace()
        assert ab**2<=sum(x*x for x in a)*sum(y*y for y in b)
        assert 2*ab<=sum(x*x for x in a)+sum(y*y for y in b)
        counts['pairing']+=1
print('PASS exact center pressure, collar faces and force algebra:',counts)

# Independent root exact check for the support-compressed Woodbury order:
# use non-symmetric invertible rational matrices with a perturbation on
# two selected coordinates. Analytic partial Fourier estimates are separate.
from sympy import diag, zeros
root_count=dict(woodbury=0,det=0,sheet=0,force=0)
for n in (3,4,5,6):
    for j in range(12):
        A=Matrix(n,n,[rng.randrange(-2,3) for _ in range(n*n)])+16*eye(n)
        G=A.inv()
        inds=[0,n-1]
        J=eye(n)[:,inds]
        delta=Matrix(2,2,[F(rng.randrange(-2,3),7) for _ in range(4)])
        H=J.T*G*J
        C=eye(2)+H*delta
        Anew=A+J*delta*J.T
        got=G-G*J*delta*C.inv()*J.T*G
        assert got*Anew==eye(n) and Anew*got==eye(n)
        root_count['woodbury']+=2
        assert Anew.det()/A.det()==C.det()
        root_count['det']+=1
        # Support-projected trace expansion for a true endpoint pair.
        E=J*Matrix(2,2,[rng.randrange(-3,4) for _ in range(4)])*J.T
        K=eye(n)[:,[1,n-1]]
        T=K*Matrix(2,2,[rng.randrange(-3,4) for _ in range(4)])*K.T
        assert (G*E*G*T).trace()==(K.T*G*J*(J.T*E*J)*J.T*G*K*(K.T*T*K)).trace()
        root_count['force']+=1
# Rational one-dimensional sum proxy for the squared inverse shell price
# with mass m=1/q and N≥q², and the harmonic-series majorant in the proof.
for q in range(2,33):
    n=q*q
    mt=F(1,q)
    term=sum(F(1,n)/(mt*mt+F(k,n)**2) for k in range(n//2+1))
    assert term <= 4*q
    root_count['sheet']+=1
print('PASS root supported Woodbury and endpoint trace',root_count)
