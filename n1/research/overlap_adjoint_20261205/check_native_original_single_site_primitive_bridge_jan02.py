"""Exact rational quaternion and modular coordinate checks; not native Lean."""
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(29)
one=(F(1),F(0),F(0),F(0))
def mul(a,b):
    w,x,y,z=a; t,i,j,k=b
    return (w*t-x*i-y*j-z*k,w*i+x*t+y*k-z*j,w*j-x*k+y*t+z*i,w*k+x*j-y*i+z*t)
def inv(a):
    return a[:1]+tuple(-v for v in a[1:])
def q(T):
    ss=sum(t*t for t in T)
    return ((1-ss)/(1+ss),)+tuple(2*t/(1+ss) for t in T)
def adj(a):
    w,x,y,z=a; v=(x,y,z)
    basis=[(F(0),)+tuple(F(i==j) for i in range(3)) for j in range(3)]
    return [[mul(mul(a,basis[j]),inv(a))[i+1] for j in range(3)] for i in range(3)]
def mm(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
for _ in range(100):
    v=q([F(rng.randint(-20,20),19) for _ in range(3)])
    R=adj(v); w=v[0]; wv=v[1:]
    s=sum(t*t for t in wv)
    D=[[2*F(i==j)-R[i][j]-R[j][i] for j in range(3)] for i in range(3)]
    assert D==[[4*(s*F(i==j)-wv[i]*wv[j]) for j in range(3)] for i in range(3)]
    assert mm(D,D)==[[4*s*e for e in row] for row in D]
    chord2=2*(1-w)
    assert s<=chord2
# Native fundamental plaquette compared in all signed orientation orders
# against the same one-site Paper field, then verify translated cell roots.
cases=0
for M,L in [(2,3),(3,3)]:
    N=M*L; cf=tuple(rng.randrange(N) for _ in range(4)); cc=tuple(rng.randrange(M) for _ in range(4))
    def re(x,c,n): return tuple((i+j+1)%n for i,j in zip(x,c))
    def ir(x,c,n): return tuple((i-j-1)%n for i,j in zip(x,c))
    def step(x,i,n): return tuple((a+int(j==i))%n for j,a in enumerate(x))
    def base(x,i):
        p=sum((j+1)*a for j,a in enumerate(x))+17*i
        return q([F((p*(k+2)+k)%11-5,31) for k in range(3)])
    def paper(x,i): return base(ir(x,cf,N),i)
    def plaq(x,i,j,n,U):return mul(mul(U(x,i),U(step(x,i,n),j)),inv(mul(U(x,j),U(step(x,j,n),i))))
    for _ in range(30):
        x=tuple(rng.randrange(N) for _ in range(4))
        y=re(x,cf,N)
        for i,j in product(range(4),repeat=2):
            if i==j:continue
            assert plaq(x,i,j,N,base)==plaq(y,i,j,N,paper)
            assert plaq(x,i,j,N,base)==inv(plaq(x,j,i,N,base))
            cases+=1
    for y in product(range(M),repeat=4):
        root=tuple(L*a for a in y)
        pf=re(root,cf,N); pc=re(y,cc,M)
        shift_f=tuple((a+1-(L-1)//2)%N for a in cf)
        shift_c=tuple((a+1)%M for a in cc)
        zf=tuple((a-b)%N for a,b in zip(pf,shift_f))
        zc=tuple((a-b)%M for a,b in zip(pc,shift_c))
        assert zf==tuple((L*a+(L-1)//2)%N for a in zc)
print(f"100 exact sharp chord identities; {cases} exact native/reindexed oriented plaquettes and all centered roots PASS")
