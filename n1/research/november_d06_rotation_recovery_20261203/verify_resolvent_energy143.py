"""Exact finite checks of actual-domain energy algebra; not Wilson samples."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha1
from math import isqrt

here=Path(__file__).resolve().parent
scope=Path("n1/research/november_d06_rotation_recovery_20261203")
root=here.parents[2] if here.name==scope.name else here.parent/"r143_leads/replay_repo"
pins={"good_domain141.md":"bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0",
"good_review141.md":"6d73c0da2e392b5015241bb78a0f1bc83ab5fb9d",
"clock_moments142.md":"a2a17e0e83922af8f7c2f4384b3c893bfd508152",
"clock_moments_referee142.md":"7149ebee4b75894ef926acb9355ea66a0fd1002e",
"collective134.md":"97ad7d945335f44be0571344c4142ff9559f9e96",
"clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
"shell138.md":"6bf754a651082b9ff57b44d850b4f1259549b767",
"hodge141.md":"eea11f616385cf6e5717621754a39960232c3547",
"hodge_static142.md":"8c3c379bef44cd5e3f5e801d45583a260f5b7e80"}
for n,h in pins.items():
    b=(root/scope/n).read_bytes()
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==h,n

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mul(A,x):return [dot(r,x) for r in A]
def sub(a,b):return [x-y for x,y in zip(a,b)]
def solve(A,b):
    n=len(b);M=[list(row)+[rhs] for row,rhs in zip(A,b)]
    for j in range(n):
        i=next(i for i in range(j,n) if M[i][j]);M[i],M[j]=M[j],M[i]
        q=M[j][j];M[j]=[x/q for x in M[j]]
        for i in range(n):
            if i!=j:
                q=M[i][j];M[i]=[x-q*y for x,y in zip(M[i],M[j])]
    return [r[-1] for r in M]
def mat_for_cells(n,cells,norm):
    # Exact piecewise-linear finite variation on unit cells of a circle,
    # with cell-by-cell stiffness and mass integrals. Boundary nodes
    # are retained by the reflecting domain, zero on Dirichlet.
    K=[[F(0) for _ in range(n)] for _ in range(n)]
    M=[[F(0) for _ in range(n)] for _ in range(n)]
    for i,j,h in cells:
        for k in (i,j):
            K[k][k]+=1/(h*norm)
            M[k][k]+=h/(3*norm)
        K[i][j]-=1/(h*norm);K[j][i]-=1/(h*norm)
        M[i][j]+=h/(6*norm);M[j][i]+=h/(6*norm)
    return K,M
def add(K,M,l):return [[x+l*y for x,y in zip(a,b)] for a,b in zip(K,M)]
def energy(K,M,l,x):return dot(x,mul(add(K,M,l),x))
def cut(A,idx):return [[A[i][j] for j in idx] for i in idx]

proj=0
for n in (5,6,8):
 for j in (2,3,4):
  if j>=n-1:continue
  hs=[F(1+i%3,2) for i in range(n)]
  length=sum(hs)
  good=sum(hs[:j]);r=1-good/length
  cells=[(i,(i+1)%n,hs[i]) for i in range(n)]
  K,M=mat_for_cells(n,cells,length)
  KG,MG=mat_for_cells(j+1,cells[:j],good)
  KB,MB=mat_for_cells(n,cells[j:],length)
  idx=list(range(1,j))
  for l in map(F,('1/50','1/7','1','5')):
   for seed in range(1,5):
    raw=[F((seed*i*i+2*i)%7-3) for i in range(n)]
    mean=dot([F(1)]*n,mul(M,raw));g=[x-mean for x in raw];assert dot([F(1)]*n,mul(M,g))==0
    rhs=[l*x for x in mul(M,g)]
    f=solve(add(K,M,l),rhs)
    ga=g[:j+1];fa=f[:j+1]
    rhsg=[l*x for x in mul(MG,ga)]
    R=solve(add(KG,MG,l),rhsg)
    di=solve(cut(add(KG,MG,l),idx),[rhsg[i] for i in idx])
    D=[F(0)]+di+[F(0)]
    A=add(KG,MG,l)
    assert all(mul(A,sub(fa,D))[i]==0 for i in idx)
    assert all(mul(A,sub(R,D))[i]==0 for i in idx)
    ed=energy(KG,MG,l,D)
    assert energy(KG,MG,l,sub(fa,D))==energy(KG,MG,l,fa)-ed
    assert energy(KG,MG,l,sub(R,D))==energy(KG,MG,l,R)-ed
    assert l*(dot(g,mul(M,f))-(1-r)*dot(ga,mul(MG,D)))==energy(KB,MB,l,f)+(1-r)*energy(KG,MG,l,sub(fa,D))
    assert l*(dot(ga,mul(MG,R))-dot(ga,mul(MG,D)))==energy(KG,MG,l,sub(R,D))
    assert energy(KG,MG,l,sub(fa,R))<=2*(energy(KG,MG,l,sub(fa,D))+energy(KG,MG,l,sub(R,D)))
    proj+=1

# Complex phase-sector integrand and rational vectors with sector margin.
sector=0
for x,y in product([F(i,3) for i in range(-9,10)],repeat=2):
    A=7*x*x+y*y;B=6*x*y
    assert 7*B*B<=9*A*A
    assert 2*abs(x*y)<=x*x/2+2*y*y
    sector+=1
checks=0
for a,b,lambdaM in product([F(1,7),F(1),F(12)],[F(0),F(1,2),F(1),F(-1)],[F(1,4),F(2),F(20)]):
    # z in sector angle <=120°, with rational directions cos ≥−1/2.
    for cr,ci in [(F(1),F(0)),(F(0),F(1)),(F(-5,13),F(12,13)),(F(-5,13),F(-12,13))]:
        x=a;y=a*b
        # slope bounded by 3/sqrt7; worst angle at 120°+48.6°.
        assert 7*y*y<=9*x*x
        assert (x+lambdaM*cr)**2+(y+lambdaM*ci)**2>=lambdaM**2/100
        checks+=1

price=0
for n in (2,8,64,256):
    r=F(n**4,n**24)
    assert r==F(1,n**20)
    assert r**3==F(1,n**15)**4
    assert F(n**2*n**18,n**20)==F(n*n**19,n**20)==1
    # complex p8 norm after <=a^-2 factor, fixed and joint
    for a2 in (F(1,n**2),F(1,n)):
        err_sq=F(1,n**15)/a2**2
        assert err_sq<=F(1,n**11)
        price+=1
# Selected longer clock t=a^-4/3, h^-9/2 / h^-6.
# Use N=b^6 to keep all half/third powers exact in both calendars.
shear=0
for b in (2,3,5,9):
    N=b**6
    for a,T in [(F(1,N),b**8),(F(1,b**3),b**4)]:
        virtual_cross=a*a*F(1,b**45)*T**4*F(isqrt(T))
        virtual_square=a*a*F(1,N**15)*T**6
        assert virtual_cross==F(1,b**45)/a**4
        assert virtual_square==F(1,N**15)/a**6
        assert virtual_cross<=F(1,b**21)
        assert virtual_square<=F(1,N**9)
        shear+=1
print("PASS",len(pins),"authentic pins;",proj,"finite variational circle projection/removed-energy identities;",sector,"p8 and Young guards;",checks,"complex sector fixtures;",price,"source-gradient price checks;",shear,"selected shear endpoint prices")
