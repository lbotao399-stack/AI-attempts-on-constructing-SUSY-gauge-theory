"""R116 exact finite algebra. Not a test of the analytical thermal estimate."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb
import sympy as sp

t, x, y, z = sp.symbols('t x y z')
u = (x,y,z)
vs = (t, *u)
def eps(a,b,c):
    return 0 if len({a,b,c}) != 3 else (1 if (a,b,c) in [(0,1,2),(1,2,0),(2,0,1)] else -1)
def reduce_sphere(p):
    return sp.Poly(sp.expand(p),t).rem(sp.Poly(t*t+sum(v*v for v in u)-1,t)).as_expr().expand()
def deriv(p,a):
    return reduce_sphere(-u[a]*sp.diff(p,t)/2 + sum(
        (t*int(a==b)+sum(eps(a,c,b)*u[c] for c in range(3)))*sp.diff(p,u[b])/2
        for b in range(3)))
def jd(p,a,beta):
    return reduce_sphere(deriv(p,a)-beta*u[a]*p/2)

# Inductive expansion into constant-coefficient derivative words on k or t k.
# Dictionary (derivative tuple, base exponent t=0 or 1) -> coefficient.
def add(a,b):
    c=a.copy()
    for key,val in b.items():
        c[key]=c.get(key,0)+val
    return {k:v for k,v in c.items() if v}
def scale(c,a):
    return {k:a*v for k,v in c.items() if a*v}
def DD(c,a):
    return {((a,)+word,b):v for (word,b),v in c.items()}
@lru_cache(None)
def rep_monomial(ex,beta):
    e,*m=ex
    if e>=2:
        return rep_poly(reduce_sphere(sp.prod(v**n for v,n in zip(vs,ex))),beta)
    if not sum(m):
        return {((),e):sp.Integer(1)}
    j=next(i for i,n in enumerate(m) if n)
    rest=list(ex);rest[j+1]-=1
    p=sp.prod(v**n for v,n in zip(vs,rest))
    return add(scale(DD(rep_monomial(tuple(rest),beta),j),-2/beta),
               scale(rep_poly(deriv(p,j),beta),2/beta))
def rep_poly(p,beta):
    out={}
    for ex,c in sp.Poly(reduce_sphere(p),*vs).terms():
        out=add(out,scale(rep_monomial(ex,beta),c))
    return out
@lru_cache(None)
def eval_word(word,b,beta):
    if not word:return t**b
    return jd(eval_word(word[1:],b,beta),word[0],beta)
def eval_rep(rep,beta):
    return reduce_sphere(sum(c*eval_word(w,b,beta) for (w,b),c in rep.items()))

pcount=0; adjcount=0
for beta in map(sp.Integer,[1,3,7]):
    for ex in product(range(3),range(4),range(4),range(4)):
        if sum(ex)>4:continue
        p=sp.prod(v**n for v,n in zip(vs,ex))
        assert reduce_sphere(eval_rep(rep_poly(p,beta),beta)-p)==0, (ex,beta)
        pcount+=1
    for a,b in product(range(3),repeat=2):
        delta=int(a==b)
        sym=(jd(jd(1,b,beta),a,beta)+jd(jd(1,a,beta),b,beta))/2
        rhs=delta*(1-8/beta**2*sum(jd(jd(1,c,beta),c,beta) for c in range(3))-4*t/beta)+8/beta**2*sym+4/beta*sum(eps(a,c,b)*(jd(t,c,beta)-jd(1,c,beta)/beta) for c in range(3))
        lhs=(2*t*t-1)*delta+2*u[a]*u[b]-2*t*sum(eps(a,c,b)*u[c] for c in range(3))
        assert reduce_sphere(rhs-lhs)==0,(a,b,beta)
        adjcount+=1

# Chord budget by exact squares (both sign coefficients, no floating point).
s0=Q(49,50); c=Q(97,100); limit=Q(27,50)
chord=0
for i in range(1001):
    u0=limit*Q(i,1000)
    for sign in (-1,1):
        rhs=s0+c*u0/2
        assert rhs>=0 and s0*s0+(1+sign*s0)*u0*u0<=rhs*rhs
        chord+=1
assert (1+s0-c*c/4)*limit<=s0*c
assert (1-Q(1,2048))*Q(97,100)+2*Q(1,2048)<Q(98,100)<Q(99,100)
assert Q(99,100)*limit>Q(13,25)
assert 2*Q(13,25)*4-1>3

# Pair algebra with complex numbers represented as Q(i), including equal gaps.
def norm(v):return v[0]**2+v[1]**2
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def minus(a,b):return (a[0]-b[0],a[1]-b[1])
def scl(a,s):return (a[0]*s,a[1]*s)
pairs=0; loss=0
vals=[(Q(a),Q(b)) for a,b in product(range(-1,2), repeat=2)]
for N in [2,3,5,9,17,64]:
    for q in [Q(0),Q(1,4),Q(1,2),Q(3,4),Q(1)-Q(1,N*N),Q(1)]:
        qn=q**N; qm=q**(N-1); D=(1-q)*(1-qm)
        assert (qm-q)**2<=N*D
        if q not in [0,1] and N==64 and q==1-Q(1,N*N):
            assert (qm-q)**2>30*D # cannot drop N uniformly.
            loss+=1
        for a,b,f in product(vals,repeat=3):
            s=scl(plus(a,b),Q(1,2));d=scl(minus(a,b),Q(1,2))
            direct=(1+qn)*dot(a,b)-q*norm(a)-qm*norm(b)
            derived=D*norm(s)-(1+qn+q+qm)*norm(d)+2*(qm-q)*dot(s,d)
            assert direct==derived
            assert direct>=D*norm(s)/2-(4+2*N)*norm(d)
            err=norm(minus(a,f))+norm(minus(b,f))
            assert D*norm(f)<=4*direct+(10+4*N)*err
            pairs+=1

# Exact non-Hermitian eigenbridge on a non-diagonal original X/T factorization.
bridge=0; contact=0
Y=sp.Matrix([[2,1],[0,1]]) # invertible: X=Y.TY, T=YY.T, no commutation assumed.
X=Y.T*Y; T=Y*Y.T
for entries in product(range(-1,2),repeat=4):
    F=sp.Matrix(2,2,entries)
    A=(Y.T).inv()*F*Y.T
    Ast=A.T
    assert Y.T*A==F*Y.T
    for N in (2,3,4):
        dn=sp.trace(T**N*(A*A+Ast*Ast-2*A*Ast))/2
        dx=sp.trace(X**N*F*F)-sp.trace(X**(N-1)*F*X*F.T)
        assert dn==dx,(N,F,dn,dx)
        bridge+=1

# Original order S=L X+X L*, not S^2; compare source expansion with endpoint corrections.
N=5
for ent in product(range(-1,2),repeat=4):
    L=sp.Matrix(2,2,ent); R=L.T
    S=L*X+X*R
    for j in range(1,N):
        def cc(f,g,k):
            return sp.trace(X**(N-k)*f*X**k*g)
        direct=sp.trace(X**(N-j-1)*S*X**(j-1)*S)
        four=cc(L,L,j)+cc(R,R,j)+cc(L,R,j+1)+cc(R,L,j-1)
        assert direct==four
        contact+=1
    same=sp.trace(X**(N-1)*(L*L*X+X*R*R+2*L*X*R))
    assert same==sp.trace(X**N*(L*L+R*R))+2*sp.trace(X**(N-1)*L*X*R)
    assert cc(L,R,N)-cc(L,R,0)==sp.trace(X**N*(R*L-L*R))
    contact+=2
print(f"PASS R116 transported coherent exact algebra: {pcount} polynomial conjugations, {adjcount} adjoint jets, {chord} chord squares, {pairs} stable complex spectral pairs, {loss} N-loss witness, {bridge} non-Hermitian noncommuting eigenbridges, {contact} ordered trace/contact checks")
