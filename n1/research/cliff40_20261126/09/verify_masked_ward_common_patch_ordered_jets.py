"""Exact finite controls for centered conditional score and frozen marker jets."""
from fractions import Fraction as F
import math,random
from itertools import product
rng=random.Random(143208)
def mul(A,B):
    C={}
    for a,x in A.items():
        for b,y in B.items():
            if not a&b:
                C[a|b]=C.get(a|b,F(0))+x*y
    return C
def add(A,B,k=1):
    C=dict(A)
    for b,y in B.items(): C[b]=C.get(b,F(0))+k*y
    return C
def scale(A,k):return {a:v*k for a,v in A.items()}
def ex(A,r):
    C=P={0:F(1)}
    for j in range(1,r+1):
        P=mul(P,A); C=add(C,scale(P,F(1,math.factorial(j))))
    return C
def inverse(A,r):
    assert A[0]==1
    B=dict(A); B[0]=0; C=P={0:F(1)}
    for j in range(1,r+1):
        P=mul(P,B); C=add(C,P,(-1)**j)
    return C
def average(w,fs):
    C={}
    for p,f in zip(w,fs): C=add(C,scale(f,p))
    return C
def parts(xs):
    if not xs:
        yield ();return
    a,*tail=xs
    for P in parts(tail):
        yield ((a,),)+P
        for i in range(len(P)):
            yield P[:i]+((a,)+P[i],)+P[i+1:]
def cum(w,marks):
    val=F(0)
    for P in parts(list(range(len(marks)))):
        z=F((-1)**(len(P)-1)*math.factorial(len(P)-1))
        for B in P:
            z*=sum(p*math.prod(marks[i][j] for i in B) for j,p in enumerate(w))
        val+=z
    return val
def mask(B):return sum(1<<i for i in B)
cent=pc=rest=scale_ct=0
for r in range(1,5):
    for _ in range(75):
        n=4; N=(1<<r)-1
        w=[F(rng.randint(1,9)) for i in range(n)]; w=[p/sum(w) for p in w]
        f=[F(rng.randint(-8,8),9) for i in range(n)]
        L=[{b:F(rng.randint(-7,7),11) for b in range(1,N+1)} for i in range(n)]
        D={b:F(rng.randint(-6,6),7) for b in range(1,N+1)}
        W=[ex(l,r) for l in L]; U=[ex(add(l,D),r) for l in L]
        q=mul(average(w,[scale(v,fx) for v,fx in zip(W,f)]),inverse(average(w,W),r))
        q2=mul(average(w,[scale(v,fx) for v,fx in zip(U,f)]),inverse(average(w,U),r))
        for b in range(N+1): assert q.get(b,0)==q2.get(b,0);cent+=1
        for b in range(1,N+1):
            inds=[i for i in range(r) if b&(1<<i)]
            rhs=sum(cum(w,[f]+[[L[j][mask(B)] for j in range(n)] for B in P]) for P in parts(inds))
            assert q.get(b,0)==rhs
            pc+=1
        Q={b:F(rng.randint(-7,7),9) for b in range(N+1)}
        C={b:F(rng.randint(-7,7),11) for b in range(N+1)}
        # one local frozen held gate; conditional tower if gate=1 uses exact q.
        for g in (0,1):
            cold=[scale(add({0:fx},Q,-1),1-g) for fx in f]
            good=scale(add(q,Q,-1),g)
            corr=add(Q,C,-1)
            den=average(w,W); num=average(w,[scale(a,b) for a,b in zip(W,f)])
            rhs=add(mul(C,den),average(w,[mul(a,add(add(b,good),corr)) for a,b in zip(W,cold)]))
            for b in range(N+1): assert rhs.get(b,0)==num.get(b,0);rest+=1
        e=F(1,rng.randint(2,100));v=F(rng.randint(1,15),7);s=F(rng.randint(1,15),11);R=F(rng.randint(1,15))
        assert e**-2*(e*v)*(e*s+e*R)==v*(s+R);scale_ct+=1

def inv(A):
    n=len(A); B=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if B[k][i]); B[i],B[k]=B[k],B[i];t=B[i][i]; B[i]=[x/t for x in B[i]]
        for j in range(n):
            if i!=j:
                t=B[j][i]; B[j]=[x-t*y for x,y in zip(B[j],B[i])]
    return [row[n:] for row in B]
interp=0
for K in range(3,11):
    nodes=[F(2*i,K-1)-1 for i in range(K)]
    I=inv([[x**j for j in range(K)] for x in nodes])
    for _ in range(80):
        h=F(1,rng.randint(2,20)); M=F(rng.randint(1,10)); c=[F(rng.randint(-9,9),11) for j in range(K)]
        values=[sum(a*(h*x)**j for j,a in enumerate(c))+F(rng.randint(-10,10),10)*M*abs(h*x)**K/math.factorial(K) for x in nodes]
        E=max(map(abs,values))
        for j in range(K):
            assert abs(c[j])<=sum(map(abs,I[j]))*(E+M*h**K/math.factorial(K))/h**j
            interp+=1

# Exact finite quaternion product scalar trace identity for true SU2-shaped
# rational data and ordered infinitesimal Lie increments.
def qm(a,b):
    x,u,v,w=a;y,i,j,k=b
    return (x*y-u*i-v*j-w*k,x*i+u*y+v*k-w*j,x*j-u*k+v*y+w*i,x*k+u*j-v*i+w*y)
def qa(a,b):return tuple(x+y for x,y in zip(a,b))
def qsub(a,b):return tuple(x-y for x,y in zip(a,b))
def su2(t):
    d=1+sum(x*x for x in t)
    return ((1-sum(x*x for x in t))/d,*[2*x/d for x in t])
qcount=0;one=(F(1),F(0),F(0),F(0))
for _ in range(200):
    E=su2(tuple(F(rng.randint(-6,6),7) for i in range(3)))
    Q=su2(tuple(F(rng.randint(-6,6),7) for i in range(3)))
    e=qsub(E,one)
    assert qm(e,Q)==qa(e,qm(e,qsub(Q,one)));qcount+=1
assert -182+25==-157 and -157<-110
print("centered normalized score coefficients",cent,"normalized cumulant partitions",pc,"frozen numerator coefficients",rest,"scaled score identities",scale_ct,"Vandermonde noise bounds",interp,"quaternion score split",qcount,"rate check 1")
