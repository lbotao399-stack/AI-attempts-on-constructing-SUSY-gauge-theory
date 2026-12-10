"""R124 exact scalar guards and original AP charged-block resolvent algebra.
Small torus checks do not assert separation=2000 or physical measure control."""
from fractions import Fraction as F
from itertools import product
from math import factorial

q0=F(1367,10000);q=F(13669,100000)
assert 1+6*q0/(1-5*q0)<5
assert 1+6*q/(1-5*q)<5 and 9*5*q/(1-5*q)<20
assert 1/(1-F(340,341))==341
assert 2*5*340*341*5+10<10**7
assert (sum(20**i for i in range(16))/(1-F(76,100)) < 5*20**16)
assert 5*20**16*5*9*5*2+10 <10**25
c=lambda w:(w+1/w)/2
assert 1-(c(F(712,100))-1)/(c(F(7128728,1000000))-1)>F(1,1000)
assert 2*F(126,1000)*341<86
assert 1+100*10**25<10**28
assert F(101,100)**4<2 and F(19,25)*F(101,100)<F(4,5)
def tailratio(d):return F(4,5)*F(2*d+3,2*d+1)**3
assert tailratio(2000)<F(81,100)
for d in range(2000,3000):assert tailratio(d+1)<tailratio(d)
assert 2*10**28*5000*4001**3*F(4,5)**2000/(1-F(81,100))<F(1,4)
def exp_upper(x,n=64):
    s=sum(x**i/factorial(i) for i in range(n+1))
    return s+(x**(n+1)/factorial(n+1))/(1-x/F(n+2))
for a,w in [(F(29,5),F(340)),(F(23,10),F(10)),(F(49,25),F(712,100))]:
    assert exp_upper(a)<w
for a,f in [(F(29,5),F(65,1000)),(F(23,10),F(164,1000)),(F(49,25),F(192,1000))]:
    assert a*f>F(3,8)

# Exact rational matrix tools. The 4^3 torus with AP seams and charged Cartan
# factors w,w^-1 is used only as a finite algebraic fixture.
def zeros(n,m):return [[F(0) for _ in range(m)] for _ in range(n)]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def add(A,B):return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(r,s)] for r,s in zip(A,B)]
def mul(A,B):return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def inverse(A):
    n=len(A);M=[r[:]+s for r,s in zip(A,eye(n))]
    for i in range(n):
        k=next(k for k in range(i,n) if M[k][i])
        M[i],M[k]=M[k],M[i]
        x=M[i][i];M[i]=[u/x for u in M[i]]
        for j in range(n):
            if j==i or not M[j][i]:continue
            x=M[j][i];M[j]=[a-x*b for a,b in zip(M[j],M[i])]
    return [r[n:] for r in M]
L=4;sites=list(product(range(L),repeat=3));idx={s:i for i,s in enumerate(sites)}
n=len(sites);k=F(1,8)
def plus(x,a):
    y=list(x);y[a]=(y[a]+1)%L;return tuple(y)
def Bmatrix(mark):
    B=eye(n)
    for x in sites:
        for a in range(3):
            y=plus(x,a);sg=-1 if x[a]==L-1 else 1
            w=mark.get((x,a),F(1))
            i,j=idx[x],idx[y]
            B[i][j]-=k*sg*w;B[j][i]-=k*sg/w
    return B
B=Bmatrix({});G=inverse(B)
islands=[{((0,0,0),0):F(3,2),((1,0,0),1):F(5,4)},
         {((3,2,2),2):F(7,6)}]
allmarks={m:w for island in islands for m,w in island.items()}
Ffull=Bmatrix(allmarks);Vfull=sub(Ffull,B)
pairs=[]
for island in islands:
    e=sorted({idx[x] for x,a in island}|{idx[plus(x,a)] for x,a in island});pairs.append(e)
ends=sum(pairs,[]);assert len(ends)==len(set(ends))
Gss=[[G[i][j] for j in ends] for i in ends]
V=[[Vfull[i][j] for j in ends] for i in ends]
T=add(eye(len(ends)),mul(Gss,V));Ti=inverse(T)
Gs=[[G[i][j] for j in ends] for i in range(n)]
sG=[[G[i][j] for j in range(n)] for i in ends]
W=sub(G,mul(mul(mul(Gs,V),Ti),sG))
assert mul(Ffull,W)==eye(n) and mul(W,Ffull)==eye(n)
for island,e in zip(islands,pairs):
    B1=Bmatrix(island);V1=sub(B1,B)
    Vs=[[V1[i][j] for j in e] for i in e]
    G1=inverse(B1)
    D=add(eye(len(e)),mul([[G[i][j] for j in e] for i in e],Vs))
    Di=sub(eye(len(e)),mul([[G1[i][j] for j in e] for i in e],Vs))
    assert mul(D,Di)==eye(len(e)) and mul(Di,D)==eye(len(e))
# resolvent difference after making one island real, same exact identity used for local exterior average.
B1=Bmatrix(islands[0]);G1=inverse(B1)
assert sub(W,G1)==mul(mul(W,sub(B1,Ffull)),G1)
print("PASS: exact one-island prices, square margin, 1000 shell ratio checks, separation and log slack; 64-site original AP charged multi-island Woodbury and each diagonal-inverse/resolvent identity")
