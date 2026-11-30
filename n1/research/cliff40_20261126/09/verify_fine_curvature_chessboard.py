"""Exact finite algebra checks; not a physical statistical-limit proof."""
from itertools import product
from fractions import Fraction as Q
import sympy as S
I=S.I
sigma1=S.Matrix([[0,1],[1,0]]); sigma2=S.Matrix([[0,-I],[I,0]]); sigma3=S.diag(1,-1)
C=S.kronecker_product(sigma1,I*sigma2); Id=S.eye(4)
g=(S.kronecker_product(sigma3,S.eye(2)),)+tuple(-S.kronecker_product(sigma2,s) for s in (sigma1,sigma2,sigma3))
assert C.T==-C and C*C==-Id
assert C[0,1]*C[2,3]-C[0,2]*C[1,3]+C[0,3]*C[1,2]==-1
nspin=ncone=0
# Monomial exterior products with exact coefficients in Gaussian integers.
def mul(a,b):
    if a is None or b is None: return None
    u,x=a; v,y=b
    if u&v: return None
    inv=sum((v&((1<<i)-1)).bit_count() for i in range(8) if (u>>i)&1)
    return u|v,S.expand((-1)**inv*x*y)
for n in range(4):
    R=-C*g[n]; Pp=(Id+g[n])/2; Pm=(Id-g[n])/2
    assert R.T==R and R.det()==1 and R*R.conjugate()==Id and R.H*R==Id
    assert -R.T*C.conjugate()*R==C
    for j in range(4):
        assert -R.T*(C*g[j]).conjugate()*R==(-1 if j==n else 1)*C*g[j]; nspin+=1
    assert R.T*Pm==-(C*Pp).T and R.T*Pp==(C*Pm).T
    assert Pp.H==Pp and Pp*Pp==Pp and Pm.H==Pm and Pm*Pm==Pm
    nspin+=8
    def refl(a):
        if a is None:return None
        mask,c=a; out=(0,S.conjugate(c))
        for i in reversed(range(8)):
            if not (mask>>i)&1:continue
            j=next(j for j in range(4) if R[i%4,j]!=0)
            out=mul(out,(1<<((0 if i>=4 else 4)+j),R[i%4,j]))
        return out
    for i,j in product(range(16),repeat=2):
        f=(i<<4,1+I); h=(j<<4,2-I); p=mul(f,h)
        assert mul(mul(refl(f),f),mul(refl(h),h))==mul(refl(p),p)
        assert refl(refl(f))==f; ncone+=1
    top=(240,1+2*I); assert mul(refl(top),top)==(255,5)
# Exact periodic sparse block matrix and antiperiodic seam: traces agree
# before any coarse-cell winding. Includes arbitrary internal 2x2 entries.
def mm(A,B):
    c={}; rows={}
    for (j,k),b in B.items(): rows.setdefault(j,[]).append((k,b))
    for (i,j),a in A.items():
        for k,b in rows.get(j,[]):c[i,k]=c.get((i,k),0)+a*b
    return {e:a for e,a in c.items() if a}
def tr(A):return sum(a for (i,j),a in A.items() if i==j)
ntrace=0
for n in (4,6,8,10):
  for seam in (0,1):
    A={}; B={}; M=2*n
    for x,i,j in product(range(n),range(2),range(2)):
      A[2*x+i,2*x+j]=B[2*x+i,2*x+j]=Q(1+x+2*i+3*j,11)
      for d in (-1,1):
        y=(x+d)%n; a=Q(1+(x+3*i+5*j+7*d)%19,23)
        A[2*x+i,2*y+j]=a; B[2*x+i,2*y+j]=-a if {x,y}=={seam,(seam+1)%n} else a
    U=V={(i,i):Q(1) for i in range(M)}
    for k in range(1,n+1):
        U=mm(U,A); V=mm(V,B)
        if k<n: assert tr(U)==tr(V); ntrace+=1
        else: assert tr(U)!=tr(V)
# Even-torus unequal wall count under both duplicated reflections.
nwall=0
for n,d in ((2,1),(4,1),(6,1),(2,2),(4,2)):
    sites=list(product(range(n),repeat=d)); idx={x:i for i,x in enumerate(sites)}
    def step(x,j): return x[:j]+((x[j]+1)%n,)+x[j+1:]
    edges=[(x,step(x,j)) for x in sites for j in range(d)]
    masks=range(1<<len(sites)) if len(sites)<=6 else range(0,1<<len(sites),257)
    for mask in masks:
      label=lambda x:(mask>>idx[x])&1; old=sum(label(x)!=label(y) for x,y in edges)
      for axis in range(d):
       for cut in range(n):
        plus=lambda x:((x[axis]-cut)%n)<n//2
        mirror=lambda x:x[:axis]+((2*cut-1-x[axis])%n,)+x[axis+1:]
        A=lambda x:label(x if plus(x) else mirror(x)); B=lambda x:label(mirror(x) if plus(x) else x)
        cross=sum(plus(x)!=plus(y) and label(x)!=label(y) for x,y in edges)
        a=sum(A(x)!=A(y) for x,y in edges); b=sum(B(x)!=B(y) for x,y in edges)
        assert a+b==2*(old-cross); nwall+=1
# All 1D adjacent fine sites share some shifted two-cell tile; Cartesian
# choices yield sixteen tilings in 4D, odd cell centering incl wraps.
ntilings=0
for L in (3,5,7):
 for n in (4,8):
  h=(L-1)//2; N=L*n
  for x in range(N):
    a=((x+h)//L)%n; b=((x+1+h)//L)%n
    assert any(((a-sh)%n)//2==((b-sh)%n)//2 for sh in (0,1)); ntilings+=1
print(f'PASS exact spin {nspin}, exterior cone/involution {ncone}, trace winding {ntrace}, wall identities {nwall}, tiling axes {ntilings}')
