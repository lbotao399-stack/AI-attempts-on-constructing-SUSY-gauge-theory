"""Exact finite covariance truncation, normalized Wick density, weak-path and cold algebra.
Not a physical lattice simulation."""
from fractions import Fraction as F
from itertools import combinations,product
from math import factorial
from random import Random
rng=Random(143208524)

def inv(A):
    n=len(A);B=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        k=next((k for k in range(i,n) if B[k][i]),None)
        if k is None:return None
        B[i],B[k]=B[k],B[i];v=B[i][i];B[i]=[x/v for x in B[i]]
        for j in range(n):
            if i!=j:
                v=B[j][i];B[j]=[x-v*y for x,y in zip(B[j],B[i])]
    return [r[n:] for r in B]
def mm(A,B):
    return [[sum((a*b for a,b in zip(row,col)),F(0))for col in zip(*B)]for row in A]
def ma(A,B):return [[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
def ms(A,s):return [[s*a for a in row]for row in A]
def tr(A):return list(map(list,zip(*A)))
def I(n):return [[F(i==j)for j in range(n)]for i in range(n)]
def pf(A):
    n=len(A)
    if n==0:return F(1)
    if n%2:return F(0)
    return sum(((-1)**(j-1)*A[0][j]*pf([[A[i][k]for k in range(1,n)if k!=j]for i in range(1,n)if i!=j])for j in range(1,n)),F(0))
def det(A):
    n=len(A);B=[r[:]for r in A];q=F(1)
    for i in range(n):
        k=next((k for k in range(i,n) if B[k][i]),None)
        if k is None:return F(0)
        if k!=i:B[i],B[k]=B[k],B[i];q=-q
        p=B[i][i];q*=p
        for j in range(i+1,n):
            t=B[j][i]/p;B[j]=[x-t*y for x,y in zip(B[j],B[i])]
    return q
def rc():return F(rng.randint(-3,3),rng.randint(1,5))
def plus(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items()if v}
def scale(a,s):return {k:v*s for k,v in a.items()if v*s}
def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            k=i|j
            parity=sum((j&((1<<d)-1)).bit_count()for d in range(i.bit_length())if i>>d&1)
            c[k]=c.get(k,F(0))+(-1)**parity*x*y
    return {k:v for k,v in c.items()if v}
one={0:F(1)}
def prod_poly(xs):
    a=one
    for b in xs:a=mul(a,b)
    return a
def esum(xs):
    a={}
    for b in xs:a=plus(a,b)
    return a
def gen(i):return {1<<i:F(1)}
def ep(a,maxdeg=12):
    assert 0 not in a
    p=one;v=one
    for k in range(1,maxdeg+1):
        p=scale(mul(p,a),F(1,k));v=plus(v,p)
        if not p:break
    return v
NPH=5
def free(A):
    return {(1<<(NPH+i))|(1<<(NPH+j)):-A[i][j]for i,j in combinations(range(len(A)),2)if A[i][j]}
def extract(a,n):
    mask=((1<<n)-1)<<NPH
    return {k^mask:v for k,v in a.items()if k&mask==mask}
def wick(G,X):
    out={}
    for k,v in X.items():
        slots=[i for i in range(len(G))if k>>(NPH+i)&1]
        ext=k&((1<<NPH)-1)
        q=pf([[G[i][j]for j in slots]for i in slots])
        out[ext]=out.get(ext,F(0))+q*v
    return {k:v for k,v in out.items()if v}
def source_poly(S):
    # All original three Ward tags, linear+cubic, canonical chi and one shared theta.
    rows=[]
    for r in (1,2,3,4):
        rows.extend(scale(mul(gen(r),gen(NPH+i)),rc())for i in S)
        if r<4 and len(S)>=3:
            i,j,k=rng.choice(list(combinations(S,3)))
            rows.append(scale(prod_poly([gen(r),gen(NPH+i),gen(NPH+j),gen(NPH+k)]),rc()))
    source=ep(esum(rows))
    mark={}
    for r in (1,2,3):
        mark=plus(mark,scale(gen(r),rc()))
        i,j=rng.choice(list(combinations(S,2)))
        mark=plus(mark,scale(prod_poly([gen(r),gen(NPH+i),gen(NPH+j)]),rc()))
        if len(S)>=4:
            mark=plus(mark,scale(prod_poly([gen(r)]+[gen(NPH+i)for i in S[:4]]),rc()))
    return mul(source,plus(one,mul(gen(0),mark)))

cov=sing=0
for trial in range(110):
    n=6
    # Random compact skew covariance; tests use exact rationals only.
    while True:
        G=[[F(0)for j in range(n)]for i in range(n)]
        for i,j in combinations(range(n),2):G[i][j]=rc();G[j][i]=-G[i][j]
        A=inv(G)
        if A is not None:break
    S=sorted(rng.sample(range(n),rng.choice((2,3,4))))
    m=len(S);e=[[F(i==j)for j in S]for i in range(n)];et=tr(e)
    R=[[G[i][j]for j in S]for i in S]
    if trial%10==0:
        # A deliberately singular compressed target, allowed if full updated covariance invertible.
        D=ms(R,-1)
    else:
        D=[[F(0)for j in range(m)]for i in range(m)]
        for i,j in combinations(range(m),2):D[i][j]=rc()/100;D[j][i]=-D[i][j]
    dd=mm(mm(e,D),et);Gp=ma(G,dd);Ap=inv(Gp)
    if Ap is None:continue
    N=inv(ma(I(m),mm(mm(et,mm(A,e)),D)))
    assert N is not None
    formula=ma(A,ms(mm(mm(mm(mm(mm(A,e),D),N),et),A),-1))
    assert formula==Ap and Ap==ms(tr(Ap),-1)
    d=det(ma(I(m),mm(mm(et,mm(A,e)),D)))
    assert (pf(Ap)/pf(A))**2==1/d
    Gshort=Gp # restrict X supported on S
    X=source_poly(S)
    expected=wick(Gshort,X)
    # normalized density correction R_S includes Pf(A)/Pf(A').
    rs_free=free(ma(Ap,ms(A,-1)))
    rfactor=scale(ep(rs_free),pf(A)/pf(Ap))
    actual=wick(G,mul(rfactor,X))
    assert actual==expected
    assert wick(G,rfactor)==one
    # independently direct normalized Berezin checked using full updated precision.
    assert scale(extract(mul(ep(free(Ap)),X),n),(-1)**(n//2)/pf(Ap))==expected
    if det(ma(R,D))==0:sing+=1
    cov+=1

# An explicit invertible full covariance with singular short compressed block.
G=[[F(0)for j in range(4)]for i in range(4)]
G[0][2]=G[1][3]=F(1);G[2][0]=G[3][1]=F(-1)
A=inv(G);assert A and det([[G[i][j]for j in (0,1)]for i in (0,1)])==0
X=source_poly([0,1]);assert wick(G,X)==scale(extract(mul(ep(free(A)),X),4),1/pf(A))
sing+=1

# Fixed finite exterior marked polynomial under nonlinear proof-coordinate
# change y=x+p a x²+p² b x³, including actual Jacobian and density expansion.
# Coefficients in p truncated through 2, Y polynomial, exterior labels.
def s_add(A,B):
    C=A.copy()
    for k,v in B.items():C[k]=C.get(k,F(0))+v
    return {k:v for k,v in C.items()if v}
def s_scale(A,c):return {k:v*c for k,v in A.items()if v*c}
def s_mul(A,B):
    C={}
    for (p,y,m),v in A.items():
        for (q,z,n),w in B.items():
            if p+q>2 or m&n:continue
            parity=sum((n&((1<<i)-1)).bit_count()for i in range(m.bit_length())if m>>i&1)
            k=(p+q,y+z,m|n)
            C[k]=C.get(k,F(0))+(-1)**parity*v*w
    return {k:v for k,v in C.items()if v}
sone={(0,0,0):F(1)}
def sub_y(A,Y):
    out={}
    for (p,y,m),v in A.items():
        t={(p,0,m):v}
        for _ in range(y):t=s_mul(t,Y)
        out=s_add(out,t)
    return out
def integrate(A,K):
    out={}
    for (p,y,m),v in A.items():
        if y%2:continue
        q=K**(y//2)
        for x in range(1,y,2):q*=x
        out[p,m]=out.get((p,m),F(0))+q*v
    return {k:v for k,v in out.items()if v}
path=0
for _ in range(240):
    K=F(rng.randrange(1,5),rng.randrange(1,5));a,b=rc(),rc()
    # Actual even full marked polynomial shapes: θ included at most once,
    # all selected external degrees retained in the finite algebra.
    X=sone.copy()
    for p in range(3):
        for y in range(7):
            for m in (0,6,12,3,5,9,15):
                if rng.randrange(3)==0:X[p,y,m]=rc()
    Y={(0,1,0):F(1),(1,2,0):a,(2,3,0):b}
    density=s_add(sone,{(1,3,0):-a/K,(2,4,0):-(a*a+2*b)/(2*K),(2,6,0):a*a/(2*K*K)})
    jac={(0,0,0):F(1),(1,1,0):2*a,(2,2,0):3*b}
    transformed=s_mul(s_mul(sub_y(X,Y),density),jac)
    assert integrate(transformed,K)==integrate(X,K)
    path+=1

# Finite-source inverse bound, exact relative reset and approximation margin.
fees=tower=0
for _ in range(600):
    x=abs(rc());m=rng.randrange(1,30)
    assert sum(x**k/F(factorial(k))for k in range(m+1))<=(1+x)**m
    fees+=1
    c,q,f,t,g=[rc()for i in range(5)]
    assert 1+(q-1)+(1-g)*(c*f-q)+g*(c*t-q)==(1-g)*c*f+g*c*t
    tower+=1
print("normalized finite-slot Wick/precision/Pf",cov,"singular compressed target",sing)
print("weak path full marked exterior coordinate",path,"finite source cold inverse fee",fees,"relative reset",tower)
