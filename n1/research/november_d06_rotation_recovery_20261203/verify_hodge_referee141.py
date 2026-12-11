"""Independent finite H3 review. Tiny exact matrices below are diagnostics, not Wilson data."""
from itertools import product
from math import factorial
from hashlib import sha1
from pathlib import Path
from fractions import Fraction as Q
from sympy import Matrix, I, eye, zeros, Rational as R, conjugate

here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
src=here if here.name==scope.name else here.parent/'r141_leads/replay_repo'/scope
pins={
'hodge139.md':'7951a9720f66e1c92a2437038609ba90fe35262b',
'hodge140.md':'14ef665f9fa9043de0063f0fdf6adea6184abf99',
'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'quotient_clock140.md':'bf0508cd7d4ee77ab4ee84146f989119e38eb318',
}
for n,h in pins.items():
    b=(src/n).read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h

# Periodic, translation-equivariant but NOT scalar convolution: a link
# anchor x and a whole history variable y; weight depends on y-x, the
# shifted copy in each coupling is essential. Orthogonal finite k fibers.
N=4
idx=lambda x,y:N*(x%N)+(y%N)
w=(2,5,7,3)
Full=zeros(N*N)
for x,y in product(range(N),repeat=2):
    r=(y-x)%N
    m=idx(x,y)
    Full[m,m]=1+w[r]+w[(r+1)%N]+2
    Full[m,idx(x+1,y)]=-w[r];Full[m,idx(x-1,y)]=-w[(r+1)%N]
    Full[m,idx(x,y+1)]=-1; Full[m,idx(x,y-1)]=-1
assert Full==Full.T
D=zeros(N); L=zeros(N); RR=zeros(N); S=zeros(N)
for r in range(N):
    D[r,r]=1+w[r]+w[(r+1)%N]+2
    D[r,(r-1)%N]=-1; D[r,(r+1)%N]=-1
    L[r,(r-1)%N]=-w[r]; RR[r,(r+1)%N]=-w[(r+1)%N]
assert L.T==RR
B={-1:RR,0:D,1:L}
Us=[]
for k in range(N):
    zz=I**k; U=zeros(N*N,N)
    for x,y in product(range(N),repeat=2):
        U[idx(x,y),(y-x)%N]=zz**x/2
    H=sum((zz**z*M for z,M in B.items()),zeros(N))
    assert U.H*U==eye(N) and (Full*U-U*H).applyfunc(lambda z:z.expand())==zeros(N*N,N) and H==H.H
    assert all(q.H*U==zeros(N) for q in Us)
    assert all((Full-U*H*U.H)[:,j] != zeros(N*N,1) for j in range(N*N))
    Us.append(U)
assert sum((U*U.H for U in Us),zeros(N*N))==eye(N*N)

# Compute the fourth directional jet of the full matrix Laurent expression
# two genuinely independent ways: lifted Fourier displacement of every
# product vs the ordered Duhamel heat coefficient at integer time order m.
V={-1:Matrix([1,-2,0,2]),0:Matrix([3,1,-1,2]),1:Matrix([0,-1,3,2])}
Vm=[sum((z**j*v/factorial(j) for z,v in V.items()),zeros(N,1)) for j in range(5)]
J=[sum((z**j*M/factorial(j) for z,M in B.items()),zeros(N)) for j in range(5)]
assert all(J[j].T==(-1)**j*J[j] for j in range(5))
assert J[0]*J[1]!=J[1]*J[0]
def weakcomps(n,s): # n parts, nonnegative, sum s
    if n==0:
        if s==0: yield ()
        return
    for v in range(s+1):
        for rest in weakcomps(n-1,s-v):
            yield (v,)+rest
direct0=V.copy()
Mpow={(0,0):eye(N)}
jets=[]; terms=0; pair_guard=[]
for m in range(6):
    direct=sum(((z-zp)**4*int((vp.T*u)[0])/Q(24) for z,u in direct0.items() for zp,vp in V.items()),Q(0))
    calc=0;pencil=0
    for js in weakcomps(m+2,4):
        l,jlist,b=js[0],js[1:-1],js[-1]
        u=Vm[b]
        for j in reversed(jlist): u=J[j]*u
        val=(-1)**l*(Vm[l].T*u)[0]
        calc+=val;terms+=1
        if l+b==2 and sorted(j for j in jlist if j)!=[1,1]: continue
        if l+b==2:pencil+=val
    assert R(direct.numerator,direct.denominator)==calc,(m,direct,calc)
    if m>=2:
        pc=0
        for l,b in weakcomps(2,2):
            pairs=Mpow[(m,2)]
            pc+=(-1)**l*(Vm[l].T*pairs*Vm[b])[0]
        assert pc==pencil
        pair_guard.append(pencil)
    nxt={}
    for z,M in B.items():
        for zz,u in direct0.items(): nxt[z+zz]=nxt.get(z+zz,zeros(N,1))+M*u
    direct0=nxt
    for j in range(min(2,m+1)+1):
        Mpow[m+1,j]=J[0]*Mpow.get((m,j),zeros(N))+J[1]*Mpow.get((m,j-1),zeros(N))
    jets.append(str(calc))
assert any(x!=0 for x in pair_guard)

# Alias counterguard F(k)=2-2 cos(Nk): sampled scalar identically zero,
# continuous fourth derivative nonzero, corrected only after weighted tail
# is summable. Periodized near-moment inequality for signed rational tails.
aliases=0
for n in (8,12,16,20,24):
    c={-n:-1,0:2,n:-1}
    assert sum(c.values())==0 and sum(v*j**4 for j,v in c.items())==-2*n**4
    for q in (2,3,5):
        c={j:Q((-1)**(abs(j)%2),q**abs(j)) for j in range(-3*n,3*n+1)}
        rep=lambda j: (j+n//2)%n-n//2
        d=sum(v*(j**4-rep(j)**4) for j,v in c.items())
        tail=sum(abs(v)*(abs(j)**4+abs(rep(j))**4) for j,v in c.items() if rep(j)!=j)
        assert abs(d)<=tail
        aliases+=1

# Price in (powers of a, beta) at R=beta² (ignoring log beta), log N~beta.
# Using beta as log N rather than log beta is essential. Positive a powers
# dominate beta powers; with a^0 the beta exponent must be negative.
def expadd(*xs): return tuple(map(sum,zip(*xs)))
def scale(k,v):return tuple(k*x for x in v)
R0=(0,Q(2));beta=(0,Q(1));a=(Q(1),0);M=(0,Q(15,16))
prices=0
for eta in (Q(1,1000),Q(1,16),Q(1,4)):
    for sel,rad in [(False,(-Q(1,2),0)),(True,(-Q(2,3),-Q(15,96)-eta))]:
        t=expadd(scale(2,rad),scale(-2,beta),scale(-2,R0))
        zero=expadd(scale(2,a),scale(4,R0),t)
        assert zero[0]>0
        one=expadd(scale(2,a),beta,scale(4,R0),scale(2,t))
        if not sel:
            assert one==(0,-3)
        else:
            vzero=expadd(scale(2,a),beta,scale(4,R0),scale(Q(3,2),t),scale(Q(1,2),M))
            assert vzero==(0,-3*eta)
            jone=expadd(scale(2,a),scale(Q(1,2),beta),scale(4,R0),scale(Q(3,2),t))
            assert jone[0]==0 and jone[1]<0
        prices+=1

print(f'{len(pins)} immutable inputs; 4 complete anchored translation fibers with nonconstant history weight; {terms} ordered fourth-jet terms, signed jets={jets}; {len(pair_guard)} exact noncommuting pure double-current pencil equalities; {aliases} weighted alias bounds + 5 exact non-identifiability fixtures; {prices} physical-price calendars.')
