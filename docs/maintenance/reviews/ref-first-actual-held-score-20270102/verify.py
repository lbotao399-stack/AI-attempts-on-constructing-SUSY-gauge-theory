from fractions import Fraction as F
from random import Random
from itertools import product
rng=Random(1127)
def det(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def inv(A):
    d=det(A)
    return [[A[1][1]/d,-A[0][1]/d],[-A[1][0]/d,A[0][0]/d]]
def mat(A,B):return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def mv(A,v):return [sum(A[i][j]*v[j] for j in range(2)) for i in range(2)]
def ip(v,w):return sum(a*b for a,b in zip(v,w))
def tr(A):return A[0][0]+A[1][1]
def rand():return F(rng.randrange(-6,7),7)
# First derivative: exact 2x2 adjugate + determinant independent quotient.
for _ in range(1500):
    a,b,c=rand(),rand(),rand()
    C=[[3+a*a,b/3],[b/3,3+c*c]]
    e,f,h=rand(),rand(),rand(); Cp=[[e,f],[f,h]]
    v=[rand(),rand()]; vp=[rand(),F(0)]
    bta=F(rng.randrange(8,14),10)
    j=F(1)+rand()**2; jp=rand()
    Ci=inv(C); Cv=mv(Ci,v)
    actual=-tr(mat(Ci,Cp))/2-bta*ip(vp,Cv)+bta*ip(Cv,mv(Cp,Cv))/2-jp/j
    # explicit numerator of v^T C^-1 v and separate derivative.
    d=det(C); dp=e*C[1][1]+h*C[0][0]-2*f*C[0][1]
    x,y=v; xp,yp=vp
    num=C[1][1]*x*x-2*C[0][1]*x*y+C[0][0]*y*y
    nump=h*x*x+2*C[1][1]*x*xp-2*(f*x*y+C[0][1]*(xp*y+x*yp))+e*y*y+2*C[0][0]*y*yp
    direct=-dp/(2*d)-bta*(nump*d-num*dp)/(2*d*d)-jp/j
    assert direct==actual
# Ordered mixed derivative position partitions vs exact square-free exponential algebra.
def parts(seq):
    if not seq:
        yield ()
    else:
        q=seq[0]
        for P in parts(seq[1:]):
            yield ((q,),)+P
            for j in range(len(P)):
                yield P[:j]+((q,)+P[j],)+P[j+1:]
def pmul(A,B):
    C={}
    for i,v in A.items():
        for j,w in B.items():
            if not i&j:C[i|j]=C.get(i|j,F(0))+v*w
    return C
def factorial(j):
    r=1
    for k in range(1,j+1):r*=k
    return r
for n in range(1,7):
    for _ in range(18):
        N=(1<<n)-1
        ff={i:rand() for i in range(1,N+1)}
        # Assign arbitrary same values to identical directions if desired;
        # positions are distinct in both algebra and partition recurrence.
        pp={0:F(1)}; exp={0:F(1)}
        for k in range(1,n+1):
            pp=pmul(pp,ff)
            for i,v in pp.items():exp[i]=exp.get(i,F(0))+v/factorial(k)
        s=F(0)
        for p in parts(tuple(range(n))):
            term=F(1)
            for b in p:term*=ff[sum(1<<j for j in b)]
            s+=term
        assert exp[N]==s
print("PASS 1500 exact actual mixed log-score matrix derivatives and 108 square-free ordered position Bell identities")
