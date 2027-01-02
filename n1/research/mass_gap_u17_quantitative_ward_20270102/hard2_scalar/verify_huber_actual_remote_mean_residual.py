from fractions import Fraction as F
from random import Random
r=Random(512)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def tr(A):return list(zip(*A))
def mv(A,b):return [dot(row,b) for row in A]
def mm(A,B):return [[dot(row,col) for col in tr(B)] for row in A]
def add(x,y):return [a+b for a,b in zip(x,y)]
def solve(A,b):
    a=[list(row)+[v] for row,v in zip(A,b)]
    n=len(a)
    for i in range(n):
        p=next(j for j in range(i,n) if a[j][i])
        a[i],a[p]=a[p],a[i]
        el=a[i][i]
        a[i]=[v/el for v in a[i]]
        for j in range(n):
            if j==i:continue
            c=a[j][i]
            a[j]=[x-c*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]
for _ in range(80):
    # Rational weighted stationary alias equations, exact energy read.
    # In a one-color fiber choose two nontrivial alias filters and
    # diagonal positive K_f, then solve actual stationary metric K_o.
    L=3
    K=[F(r.randint(1,8)),F(r.randint(1,8))]
    q=[F(r.randint(-4,4),5),F(r.randint(-4,4),5)]
    k=F(r.randint(1,7))
    b=F(r.randint(-9,9),7)
    Ko=1/(1/k+sum(q[j]**2/(L**4*K[j]) for j in range(2)))
    a=[q[j]*Ko*b/(L**4*K[j]) for j in range(2)]
    d=b-dot(q,a)
    assert k*d==Ko*b
    assert L**4*sum(K[j]*a[j]**2 for j in range(2))+k*d*d==Ko*b*b
# Exact same full selected Gram/mean identity with rows crossing patch.
nonzero=0
for _ in range(160):
    n=9;t=F(1,20)
    # local physical rows L: positive identity and oriented nearest rows
    L=[[F(i==j) for j in range(n)] for i in range(n)]
    for i in range(n-1):
        row=[F(0)]*n;row[i]=F(r.randint(1,3));row[i+1]=-1;L.append(row)
    ain=[t*r.randint(-4,4) for i in range(n)]
    f=add([-v for v in mv(L,ain)],[t*t*r.randint(-3,3) for row in L])
    A=mm(tr(L),L);j=mv(tr(L),f)
    O=list(range(2,7));outside=[i for i in range(n) if i not in O];i=4
    AO=[[A[x][y] for y in O] for x in O]
    col=solve(AO,[F(x==i) for x in O])
    mean=-dot(col,[j[x] for x in O])
    res=add(mv(A,ain),j)
    ext=sum(col[k]*sum(A[x][y]*ain[y] for y in outside) for k,x in enumerate(O))
    if ext:nonzero+=1
    assert mean-ain[i]==-dot(col,[res[x] for x in O])+ext
    assert abs(mean-ain[i])<=sum(abs(col[k])*abs(res[x]) for k,x in enumerate(O))+abs(ext)
assert nonzero>100
print('PASS 80 exact weighted A0 stationary fiber energy checks and 160 actual-form selected window residual identities; nonzero leakage:',nonzero)
