"""Independent R128 audit: compact SU(2) trigonometric path (all t), literal
Wilson variation, ordered AP commutator, and spin-normalized Fourier test.
No Monte Carlo, fitted constants, or continuum acceptance test."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from math import prod

def inc(x, r, s, L):
    return tuple((v+s)%L[i] if i==r else v for i,v in enumerate(x))
def walk(x, word, L):
    for r,s in word:
        if s==1:
            z=x; x=inc(x,r,1,L)
        else:
            x=inc(x,r,-1,L); z=x
        yield (z,r),s
def words(n,r):
    a=(n,1);b=(r,1); c=(n,-1);d=(r,-1)
    w=(a,b,c,d)
    return tuple(w[i:]+w[:i] for i in range(4))

# δS(t)=1/4 sum incidence [cos((f-h)t/2)-cos((f+h)t/2)]
# along exp(t A T3), where h runs through the *eight* transported endpoint loops.
# Independent of any Taylor/jet/normalization assumptions. Integer frequencies.
L=(4,)*4; sites=list(product(*(range(n) for n in L))); dr=range(4)
A0=((2,-2,-2,2),(-4,0,4,0),(2,0,-2,0),(0,0,0,0))
A={(x,r):A0[r][(x[0]+x[1]+2*x[2])%4] for x in sites for r in dr}
def phase(x,w):return sum(s*A[e] for e,s in walk(x,w,L))
hist=Counter()
for x in sites:
    for m,r in combinations(dr,2):
        w=words(m,r)[0];f=phase(x,w)
        for (z,j),s in walk(x,w,L):
            if j==0:continue
            for y in (z,inc(z,j,1,L)):
                for v in words(0,j):
                    h=phase(y,v)
                    hist[abs(f-h)]+=s;hist[abs(f+h)]-=s
H={i:Q(a,4*len(sites)) for i,a in sorted(hist.items()) if a}
assert sum(H.values())==0 and -sum(i*i*v for i,v in H.items())/8==-16
print('Compact t-path exact per-site deltaS polynomial, indexed by cos(j*t/2):',H)

# Exact finite-field reduction of actual unitary rational-quaternion data. The
# independent representation is 2x2 MATRIX multiplication, not quaternion products.
P=97;I=next(i for i in range(P) if i*i%P==P-1);h=pow(2,-1,P)
one=(1,0,0,1);zero=(0,0,0,0)
def add(a,b):return tuple((u+v)%P for u,v in zip(a,b))
def sub(a,b):return tuple((u-v)%P for u,v in zip(a,b))
def sc(c,a):return tuple(c*v%P for v in a)
def mm(A,B):
    a,b,c,d=A; e,f,g,h=B;return ((a*e+b*g)%P,(a*f+b*h)%P,(c*e+d*g)%P,(c*f+d*h)%P)
def inv(A):a,b,c,d=A;return (d,-b%P,-c%P,a)
def sumM(it):
    A=zero
    for B in it:A=add(A,B)
    return A
def ad(A,B):return sub(mm(A,B),mm(B,A))
def adj(A,B):return mm(mm(A,B),inv(A))
def area(A):return sc(h,sub(A,inv(A)))
def tr(A):return (A[0]+A[3])%P
def dot(A,B):return -2*tr(mm(A,B))%P
def su(w,x,y,z,den):
    m=pow(den,-1,P);return sc(m,(w-I*z,-I*x-y,-I*x+y,w+I*z))
pool=[su(*v) for v in [(1,0,0,0,1),(3,4,0,0,5),(0,0,1,0,1),(-3,0,0,4,5),(1,1,-1,1,2),(1,-1,-1,-1,2),(0,0,0,1,1)]]
assert all(mm(M,inv(M))==one for M in pool) and mm(pool[1],pool[2])!=mm(pool[2],pool[1])
L=(3,2,3,2);sites=list(product(*(range(n) for n in L)));rng=Random(324381)
U={(x,r):rng.choice(pool) for x in sites for r in dr}
def path(x,w,V=None):
    a,b=one,zero
    for e,s in walk(x,w,L):
        f=U[e] if s==1 else inv(U[e])
        df=zero if V is None else (mm(V[e],f) if s==1 else sc(-1,mm(f,V[e])))
        b=add(mm(b,f),mm(a,df));a=mm(a,f)
    return a,b
def t(f,x,r,s,ap=()):
    y=inc(x,r,s,L);u=U[x,r] if s==1 else inv(U[y,r]);sign=-1 if r in ap and not(0<=x[r]+s<L[r]) else 1
    return sc(sign,adj(u,f(y)))
def T(f,r,s,ap=()):return lambda x:t(f,x,r,s,ap)
def curlF(x,n,r,i):return area(path(x,words(n,r)[i])[0])
def RR(q,X):
    f=area(q)
    rr=sub(sub(adj(q,X),X),ad(f,X))
    assert rr==mm(ad(f,X),sub(inv(q),one))
    assert rr==add(sc(h*tr(q)-1,ad(f,X)),sc(h,ad(f,ad(f,X))))
    return rr
seamct=algebra=diff2ct=0
for n in dr:
    V={};G={};Bb={};sep=grad=direct_force=off=0
    for r in dr:
        Fp={x:curlF(x,n,r,0) if n!=r else zero for x in sites}
        Fm={x:curlF(x,n,r,1) if n!=r else zero for x in sites}
        A={x:sc(h,add(Fp[x],Fm[x])) for x in sites}
        B={x:sc(h,sub(Fp[x],Fm[x])) for x in sites}
        F={x:sc(h*h,sumM(curlF(x,n,r,i) for i in dr)) if n!=r else zero for x in sites}
        for x in sites:
            Bb[x,r]=A[x]
            assert Fm[x]==t(Fp.__getitem__,x,n,-1)
            assert F[x]==sc(h,add(A[x],t(A.__getitem__,x,r,-1)))
            V[x,r]=sc(h,add(F[x],t(F.__getitem__,x,r,1)))
            d2=sub(add(t(A.__getitem__,x,r,1),t(A.__getitem__,x,r,-1)),sc(2,A[x]))
            assert V[x,r]==add(A[x],sc(h*h,d2));diff2ct+=1
            G[x,r]=sumM(sub(curlF(x,j,r,1),curlF(x,j,r,0)) for j in dr if j!=r)
            direct_force+=dot(V[x,r],G[x,r])
            sep+=dot(A[x],sub(Fm[x],Fp[x]))
            off+=sum(dot(A[x],sub(curlF(x,j,r,1),curlF(x,j,r,0))) for j in dr if j not in (r,n))
        for x in sites:
            dA=sub(t(A.__getitem__,x,r,1),A[x])
            dG=sub(t(lambda y:G[y,r],x,r,1),G[x,r])
            grad+=dot(dA,dG)
        if n==r:continue
        psi={x:area(rng.choice(pool)) for x in sites}
        for ap in [(0,),tuple(dr)]:
            v=psi.__getitem__; tf=lambda f,s:T(f,r,s,ap)
            def Nab(f):return lambda x:sc(h,sub(t(f,x,n,1,ap),t(f,x,n,-1,ap)))
            def C(f):return lambda x:sc(h,add(t(f,x,n,1,ap),t(f,x,n,-1,ap)))
            def fw(f):return lambda x:sub(ad(V[x,r],tf(f,1)(x)),sub(Nab(tf(f,1))(x),tf(Nab(f),1)(x)))
            for x in sites:
                pp=path(x,words(n,r)[0])[0];pm=inv(path(x,words(n,r)[1])[0])
                vp=t(T(v,n,1,ap),x,r,1,ap);vm=t(T(v,n,-1,ap),x,r,1,ap)
                e=sc(h,sub(RR(pp,vp),RR(pm,vm)))
                dx=sub(V[x,r],A[x])
                expected=sub(sub(add(ad(dx,tf(v,1)(x)),ad(A[x],tf(lambda y:sub(v(y),C(v)(y)),1)(x))),ad(B[x],tf(Nab(v),1)(x))),e)
                assert fw(v)(x)==expected
                back_delta=sc(-1,tf(lambda y:ad(V[y,r],v(y)),-1)(x))
                bm=sub(back_delta,sub(Nab(tf(v,-1))(x),tf(Nab(v),-1)(x)))
                assert bm==sc(-1,tf(fw(tf(v,-1)),-1)(x));algebra+=1
                if x[n] in (0,L[n]-1) or x[r] in (0,L[r]-1):seamct+=1
    delta=-2*sum(tr(path(x,words(m,r)[0],V)[1]) for x in sites for m,r in combinations(dr,2))
    assert sep%P==0 and (delta-direct_force)%P==0 and (delta-off+grad*h*h)%P==0
print('PASS literal 2x2 compact-link force differentiation / same-plane telescope / covariant summation by parts, all 4 directions;',diff2ct,'exact endpoint clovers;',algebra,'ordered forward+inverse spin-section checks,',seamct,'boundary incidences; both thermal-only and all-AP.')

# Fourier unit-vector volume factor audited across all mixed AP/P directions.
# V^(-1/2) link field, p and q normalized: sum_x/(V sqrt(V))=1/sqrt(V).
L=(4,)*4;sites=list(product(range(4),repeat=4)); vol=len(sites);rootV=16
e=next(v for v in range(2,P) if pow(v,4,P)==P-1 and pow(v,8,P)==1)
def ch(x,p):return pow(e,sum(i*j for i,j in zip(x,p))%8,P)
for ap in [(0,),tuple(dr)]:
    p=tuple(2*rng.randrange(4)+int(j in ap) for j in dr)
    k=tuple(rng.randrange(4) for j in dr);q=tuple(p[j]+2*k[j] for j in dr)
    for j in dr:
        total=0
        for x in sites:
            y=inc(x,j,1,L);sgn=-1 if x[j]==3 and j in ap else 1
            total+=ch(x,tuple(-i for i in q))*ch(x,tuple(2*i for i in k))*pow(e,k[j],P)*ch(y,p)*sgn
        assert total*pow(rootV,-3,P)%P==pow(e,(p[j]+k[j])%8,P)*pow(rootV,-1,P)%P
print('PASS normalized one-mode Fourier volume prefactor N^-2 on both fixed spin structures.')

# Exact in-field polynomial quadrature, evaluated per plaquette. Unlike a
# weak-link expansion, this is interpolation along covariant *finite translation*.
def plaquette(U0,e0,x,w):
    W=one
    for edge,s in walk(x,w,L):
        Q=U0[edge]
        W=mm(W,(Q if s==1 else inv(Q)))
    return W
# inv above is adjugate (linear on all 2x2 quaternion matrices), not matrix inverse
# at intermediate chord values: on underlying rational unitary endpoints it is dag.
def linearize(U0,V,x,w):
    p,dp=one,zero
    for e,s in walk(x,w,L):
        q=U0[e]
        q,dq=(q,mm(V[e],q)) if s==1 else (inv(q),sc(-1,mm(inv(q),V[e])))
        dp=add(mm(dp,q),mm(p,dq));p=mm(p,q)
    return -2*tr(dp)%P
L=(3,2,3,2);sites=list(product(*(range(n) for n in L)));pc=0
for n in dr:
    Qp={(x,r):path(x,words(n,r)[0])[0] if n!=r else one for x in sites for r in dr}
    Qm={(x,r):inv(path(x,words(n,r)[1])[0]) if n!=r else one for x in sites for r in dr}
    Up={e:mm(Qp[e],u) for e,u in U.items()}
    Fp={e:area(q) for e,q in Qp.items()};Fm={e:area(q) for e,q in Qm.items()}
    A={e:sc(h,sub(Fp[e],Fm[e])) for e in Fp}
    for x in sites:
        for mu,r in combinations(dr,2):
            w=words(mu,r)[0];cells=list(walk(x,w,L))
            c=[one]+[zero]*4;ell=0
            for e,s in cells:
                u0,u1=U[e],Up[e];u0,u1=(u0,u1) if s==1 else (inv(u0),inv(u1))
                d=sub(u1,u0);ell+=h*tr(Qp[e])-1
                c=[add(mm(c[j],u0),mm(c[j-1],d) if j else zero) for j in range(5)]
            c3,c4=(-2*tr(c[i]) for i in (3,4))
            xm=inc(x,n,-1,L);xp=inc(x,n,1,L)
            p0=tr(plaquette(U,None,x,w));p1=tr(plaquette(Up,None,x,w))
            assert p1==tr(plaquette(U,None,xp,w))
            j=linearize(Up,Fp,x,w);jm=linearize(Up,Fp,xm,w)
            assert j==(-linearize(U,Fm,xp,w))%P
            delta=linearize(U,A,x,w)
            assert delta==(-2*(p1-p0)-h*(j-jm)+h*c3+c4+ell*(p0-p1))%P
            pc+=1
print('PASS',pc,'genuine nonabelian per-plaquette cubic/quartic covariant-translation certificates via ordered affine-chord products.')
