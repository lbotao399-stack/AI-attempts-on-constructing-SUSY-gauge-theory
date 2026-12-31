"""Exact finite rational tests, not an evaluation of the actual physical C."""
from fractions import Fraction as F
from itertools import combinations,product

def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def zero(n): return [[F(0) for j in range(n)] for i in range(n)]
def mm(a,b): return [[sum((a[i][k]*b[k][j] for k in range(len(b))),F(0)) for j in range(len(b[0]))] for i in range(len(a))]
def add(a,b): return [[x+y for x,y in zip(i,j)] for i,j in zip(a,b)]
def scale(a,x): return [[v*x for v in i] for i in a]
def inv(a):
    n=len(a); t=[row[:]+eye(n)[i] for i,row in enumerate(a)]
    for i in range(n):
        k=next(j for j in range(i,n) if t[j][i])
        t[k],t[i]=t[i],t[k]; p=t[i][i]; t[i]=[x/p for x in t[i]]
        for j in range(n):
            if j!=i:
                p=t[j][i];t[j]=[x-p*y for x,y in zip(t[j],t[i])]
    return [i[n:] for i in t]
def restr(a,T):return [[a[i][j] for j in T] for i in T]
def embed(a,T,n):
    b=zero(n)
    for i,u in enumerate(T):
        for j,v in enumerate(T):b[u][v]=a[i][j]
    return b
def row(a):return max(sum(abs(x) for x in i) for i in a)
nchecks=0;projection=0
for n in range(2,7):
    for seed in range(4):
        # symmetric strict diagonal dominance, rational entries.
        C=[[F(4+seed,1) if i==j else F((-1)**(i+j+seed),2**(abs(i-j)+2)) for j in range(n)] for i in range(n)]
        for R in range(1,n):
            A=[[v if abs(i-j)<=R else F(0) for j,v in enumerate(row_)] for i,row_ in enumerate(C)]
            E=add(C,scale(A,-1))
            for nT in range(1,n+1):
                for T in combinations(range(n),nT):
                    at,et,ct=restr(A,T),restr(E,T),restr(C,T)
                    f=inv(at); z=mm(f,et); q=row(z)
                    assert q<F(1,2)
                    identity=eye(nT); j=inv(add(identity,z))
                    got=mm(j,f)
                    assert got==inv(ct)
                    P=embed(identity,T,n); A0=embed(at,T,n); E0=embed(et,T,n); F0=embed(f,T,n); J0=embed(j,T,n)
                    assert mm(A0,add(P,mm(F0,E0)))==add(A0,E0)
                    assert mm(mm(J0,F0),add(A0,E0))==P
                    wanted=mm(mm(C,embed(inv(ct),T,n)),C)
                    assert mm(mm(C,embed(got,T,n)),C)==wanted
                    nchecks+=1
                    # D^T agrees with C on selected rows and columns, and
                    # empty T gives zero by separate convention.
                    for t in T:assert wanted[t]==C[t]
                    projection+=1
pchecks=0
for R,l in product(range(1,30),range(40)):
    assert (2*l*R+1)**4<=((2*R+1)*(l+1))**4
    pchecks+=1
for q,p in product([F(i,20) for i in range(11)],range(8)):
    assert F(p)/(1-q)<=2*p
print(f"PASS {nchecks} actual-order principal algebra fixtures, {projection} projected covariance fixtures, {pchecks} finite-range census, 88 half-denominator cases")
