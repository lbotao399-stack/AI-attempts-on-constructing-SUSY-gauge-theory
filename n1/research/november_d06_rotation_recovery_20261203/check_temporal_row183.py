"""Exact actual R183 SU(2) link jets and transported-time Leibniz checks."""
from itertools import product, combinations
from fractions import Fraction as F
from functools import lru_cache
from random import Random

one = (1,0,0,0)
zero = (0,0,0,0)
axes = [(0,1,0,0),(0,0,1,0),(0,0,0,1)]

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def muls(c,a): return tuple(c*x for x in a)
def sub(a,b): return add(a,muls(-1,b))
def bar(a): return (a[0],-a[1],-a[2],-a[3])
def hm(a,b):
    p,x,y,z=a; q,u,v,w=b
    return (p*q-x*u-y*v-z*w,p*u+q*x+y*w-z*v,
            p*v+q*y+z*u-x*w,p*w+q*z+x*v-y*u)
def pair(a,b): return sum(v*w for v,w in zip(a[1:],b[1:]))

# Use actual rational-link Taylor coefficients in H[t]/(t^4).
I=(one,zero,zero,zero)
Z=(zero,)*4
def ja(a,b): return tuple(add(x,y) for x,y in zip(a,b))
def js(c,a): return tuple(muls(c,x) for x in a)
def jd(a,b): return ja(a,js(-1,b))
def jb(a): return tuple(map(bar,a))
def jprod(a,b):
    return tuple(qsum(hm(a[i],b[k-i]) for i in range(k+1)) for k in range(4))
def qsum(seq):
    s=zero
    for el in seq:s=add(s,el)
    return s
def jsum(seq):
    s=Z
    for el in seq:s=ja(s,el)
    return s
def lj(a,b): return jd(jprod(a,b),jprod(b,a))
def traceb(q): return js(F(1,8),jd(q,jb(q)))
def realjet(q): return tuple((x[0],0,0,0) for x in q)

def check_fixture(N, entire=False):
    o=(0,0,0)
    def st(x,i,sg=1):return tuple((v+(sg if j==i else 0))%N for j,v in enumerate(x))
    def U(x,i):
        # Chart q_{a_i}(2t): 1+4t*a_i-8t²−16t³*a_i+O(t^4).
        return (one,muls(4,axes[i]),muls(-8,one),muls(-16,axes[i])) if x==o else I
    def path(x,dirs):
        q=I
        for i,s in dirs:
            if s>0: q=jprod(q,U(x,i)); x=st(x,i)
            else: x=st(x,i,-1); q=jprod(q,jb(U(x,i)))
        return q
    def T(x,j,sg,fun):
        y=st(x,j,sg)
        q=U(x,j) if sg==1 else jb(U(y,j))
        return jprod(jprod(q,fun(y)),jb(q))
    @lru_cache(None)
    def P(x,i,j):return path(x,[(i,1),(j,1),(i,-1),(j,-1)])
    @lru_cache(None)
    def B(x,i,j):return traceb(P(x,i,j))
    @lru_cache(None)
    def Ec(x,i,j,k):
        l=[B(x,i,j),T(x,j,1,lambda y:B(y,i,k)),B(x,j,k)]
        r=[T(x,i,1,lambda y:B(y,j,k)),B(x,i,k),T(x,k,1,lambda y:B(y,i,j))]
        return js(2,jsum(jd(lj(l[a],l[b]),lj(r[a],r[b])) for a,b in combinations(range(3),2)))
    @lru_cache(None)
    def W(x,p,q):
        d=jsum(jd(T(x,i,-1,lambda y:Ec(y,i,p,q)),Ec(x,i,p,q)) for i in range(3) if i not in (p,q))
        c=jsum(js(4*sg,lj(T(x,i,-1,lambda y:B(y,i,j)),
                           T(x,i,-1,lambda y:T(y,j,1,lambda z:B(z,i,k)))))
               for j,k,sg in ((p,q,1),(q,p,-1)) for i in range(3) if i!=j)
        return jd(d,c)
    @lru_cache(None)
    def C(x):return ja(W(x,1,0),T(x,1,-1,lambda y:W(y,1,0)))
    def O(x):
        L=js(-2,jd(js(2,C(x)),ja(T(x,0,1,C),T(x,0,-1,C))))
        assert L[0]==zero and L[1]==zero
        forces = []
        fhat = []
        for j in (1,2):
            p=P(x,0,j)
            q=T(x,j,-1,lambda y:jb(P(y,0,j)))
            Fp,Fq=traceb(p),traceb(q)
            forces.extend((Fp,Fq))
            fhat.extend((jprod(realjet(p),Fp),jprod(realjet(q),Fq)))
        G,H=jsum(forces),jsum(fhat)
        assert G[:2]==H[:2] and G[0]==zero
        # 1/4 endpoint factor and 4 in the color form cancel.
        h=8*sum(pair(L[i],H[3-i]) for i in range(4))
        lead=pair(L[2],G[1])
        assert h==8*lead
        return L[2][1:],G[1][1:],lead,h
    a=[O((t,0,0)) for t in range(N)]
    assert a[0]==((-24,0,-32),(4,-1,-1),-64,-512)
    assert a[1]==((8,0,16),(0,0,0),0,0)
    assert a[-2]==((-8,0,0),(0,0,0),0,0)
    assert a[-1]==((24,0,16),(0,1,1),16,128)
    assert all(el[0]==(0,0,0) and el[1]==(0,0,0) for el in a[2:-2])
    assert sum(el[-2] for el in a)==-48 and sum(el[-1] for el in a)==-384
    if entire:
        h={(x,y):sum(O((t,x,y))[-2] for t in range(N)) for x,y in product(range(N),repeat=2)}
        assert {p:v for p,v in h.items() if v} == {(0,0):-48,(0,1):16}
        assert sum(h.values())==-32
    return len(a)

def leibniz():
    rng=Random(183)
    counts=0
    for N in (6,7,9):
        for _ in range(12):
            def quaternion():
                a=F(rng.randint(-5,5),7)
                return ((1-a*a)/(1+a*a),*tuple(2*a/(1+a*a)*x for x in rng.choice(axes)[1:]))
            def vector():
                return (0,*[F(rng.randint(-5,5),3) for _ in range(3)])
            U=[quaternion() for t in range(N)]
            C=[vector() for t in range(N)]
            G=[vector() for t in range(N)]
            s=[F(rng.randint(-5,5),2) for t in range(N)]
            B=[muls(x,y) for x,y in zip(s,G)]
            def T(A,t,sg):
                y=(t+sg)%N; q=U[t] if sg==1 else bar(U[y])
                return hm(hm(q,A[y]),bar(q))
            def Q(A,t):return sub(muls(2,A[t]),add(T(A,t,1),T(A,t,-1)))
            def D(A,t,sg):return sub(T(A,t,sg),A[t])
            v=[pair(c,b) for c,b in zip(C,B)]
            for t in range(N):
                cross=sum(pair(D(C,t,k),D(B,t,k)) for k in (-1,1))
                assert 2*v[t]-v[(t+1)%N]-v[(t-1)%N]==pair(Q(C,t),B[t])+pair(C[t],Q(B,t))-cross
                assert Q(B,t)==sub(muls(s[t],Q(G,t)),qsum(muls(s[(t+k)%N]-s[t],T(G,t,k)) for k in (-1,1)))
                counts+=2
            assert sum(pair(Q(C,t),B[t]) for t in range(N)) == sum(pair(D(C,t,1),D(B,t,1)) for t in range(N))
            counts+=1
    return counts

if __name__ == "__main__":
    n=sum(check_fixture(N,N==6) for N in (6,9,36))
    print(f"PASS: {n} true rational-link temporal jets; exact whole N=6 spacetime fixture; {leibniz()} exact transported Leibniz and periodic adjunction assertions.")
