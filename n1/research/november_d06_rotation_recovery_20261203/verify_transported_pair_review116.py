"""Independent exact finite regressions for transported_pair116.md.
Analytical transfer/locality estimates are reviewed in prose, not certified by
these fixtures. Uses only the Python standard library and rational arithmetic.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from random import Random

rng = Random(116711)

# Quaternion differential algebra D_a exp(beta*t), independent coefficient
# differentiation on the polynomial ring. Variable exponents (t,u1,u2,u3).
def eps(a,b,c):
    if len({a,b,c}) != 3: return 0
    return 1 if (a,b,c) in ((0,1,2),(1,2,0),(2,0,1)) else -1
ONE=(0,0,0,0)
def add(p,q):
    r=p.copy()
    for k,v in q.items(): r[k]=r.get(k,Q(0))+v
    return {k:v for k,v in r.items() if v}
def scale(a,p): return {k:a*v for k,v in p.items() if a*v}
def mon(k): return {k:Q(1)}
def mul(p,q):
    r={}
    for k,v in p.items():
        for j,w in q.items():
            h=tuple(a+b for a,b in zip(k,j))
            r[h]=r.get(h,Q(0))+v*w
    return {k:v for k,v in r.items() if v}
def var(i):
    return mon(tuple(int(i==j) for j in range(4)))
def deriv(a,p):
    r={}
    for k,v in p.items():
        for j in range(4):
            if not k[j]: continue
            m=list(k); m[j]-=1
            if j==0:
                dp=scale(Q(-1,2),var(a+1))
            else:
                dp=scale(Q(int(a==j-1),2),var(0))
                for c in range(3):
                    dp=add(dp,scale(Q(eps(a,c,j-1),2),var(c+1)))
            r=add(r,scale(v*k[j],mul(mon(tuple(m)),dp)))
    return r
def red(p):
    r={}
    for k,v in p.items():
        if k[0]<2: r=add(r,{k:v}); continue
        m=(k[0]-2,*k[1:])
        nxt=mon(m)
        for j in (1,2,3):
            h=list(m); h[j]+=2
            nxt=add(nxt,scale(-1,mon(tuple(h))))
        r=add(r,scale(v,red(nxt)))
    return r
def D(a,p,beta):
    return add(deriv(a,p),scale(-beta/2,mul(var(1+a),p)))
def ev(p,q):
    return sum(v*prod(qj**kj for qj,kj in zip(q,k)) for k,v in p.items())
def prod(seq):
    r=Q(1)
    for a in seq:r*=a
    return r
def qp(a,b):
    t,*u=a;s,*v=b
    return (t*s-sum(x*y for x,y in zip(u,v)),*
        (t*v[i]+s*u[i]+sum(eps(i,j,k)*u[j]*v[k] for j in range(3) for k in range(3)) for i in range(3)))
def qinv(a): return (a[0],*(-v for v in a[1:]))
def unit():
    a=[Q(rng.randint(-4,4),rng.randint(2,7)) for _ in range(3)]
    z=sum(t*t for t in a)
    return ((1-z)/(1+z),*(2*t/(1+z) for t in a))

# A second representation of monomial t^epsilon u^m k on the formal
# derivative-word module, with base flags 0 for k, 1 for the exact tk=bk.
def combine(p,q):
    r=p.copy()
    for k,v in q.items():r[k]=r.get(k,Q(0))+v
    return {k:v for k,v in r.items() if v}
def cscale(a,p): return {k:a*v for k,v in p.items() if a*v}
@lru_cache(None)
def reprmono(k,beta):
    if k[0]>=2:
        return reprpoly(red(mon(k)),beta)
    if not any(k[1:]):
        return {((),k[0]):Q(1)}
    a=next(i for i in range(3) if k[1+i])
    kk=list(k);kk[a+1]-=1;kk=tuple(kk)
    low=reprmono(kk,beta)
    r={((a,*seq),flag):-2*v/beta for (seq,flag),v in low.items()}
    return combine(r,cscale(2/beta,reprpoly(deriv(a,mon(kk)),beta)))
def reprpoly(p,beta):
    r={}
    for k,v in p.items():
        r=combine(r,cscale(v,reprmono(k,beta)))
    return r
@lru_cache(None)
def word(seq,flag,beta):
    p=var(0) if flag else mon(ONE)
    for a in reversed(seq): p=D(a,p,beta)
    return p

# Raw coordinate and adjoint identities.
quat_cases=0
for beta in map(Q,[1,2,5,9]):
    for z in range(22):
        q=unit();h=unit();g=qp(qinv(q),h)
        kg=tuple(q[0]*h[i]+4/beta*sum(qp(tuple(Q(int(j==a+1),2) for j in range(4)),h)[i]*ev(D(a,mon(ONE),beta),q) for a in range(3)) for i in range(4))
        assert kg==g
        for a,b in product(range(3),repeat=2):
            sym=scale(Q(1,2),add(D(a,D(b,mon(ONE),beta),beta),D(b,D(a,mon(ONE),beta),beta)))
            assert q[a+1]*q[b+1]==4/beta**2*ev(sym,q)+(q[0]/beta if a==b else 0)
            Lap=sum(ev(D(c,D(c,mon(ONE),beta),beta),q) for c in range(3))
            assert q[0]**2==1-4/beta**2*Lap-3*q[0]/beta
            assert q[0]*q[a+1]==-2/beta*ev(D(a,var(0),beta),q)+2/beta**2*ev(D(a,mon(ONE),beta),q)
            # conjugation of pure imaginary unit quaternion by q^{-1}
            direct=qp(qp(qinv(q),tuple(Q(int(j==b+1)) for j in range(4))),q)[a+1]
            transformed=(int(a==b)*(1-8/beta**2*Lap-4*q[0]/beta)+8/beta**2*ev(sym,q)+4/beta*sum(eps(a,c,b)*(ev(D(c,var(0),beta),q)-ev(D(c,mon(ONE),beta),q)/beta) for c in range(3)))
            assert direct==transformed
            quat_cases+=1
degrees=0
for beta in (Q(3,2),Q(8)):
    for k in product(range(5),repeat=4):
        if sum(k)>4:continue
        formal=reprmono(k,beta)
        assert all(flag in (0,1) for _,flag in formal)
        for _ in range(3):
            q=unit()
            assert ev(mon(k),q)==sum(v*ev(word(seq,flag,beta),q) for (seq,flag),v in formal.items())
            degrees+=1

# All exact rational comparisons: sharp norm majorant avoiding square roots;
# direct quaternion shifts tested with rational chord lengths from a rational
# scalar half angle and rational axis.
s0=Q(49,50);d0=Q(27,50);c=Q(97,100)
assert (1+s0-c*c/4)*d0<s0*c
assert (1-Q(1,2048))*c+2*Q(1,2048)<Q(98,100)
assert Q(99,100)*d0>Q(13,25)
assert Q(104,25)-1>3
chord_cases=0
for m in range(1,35):
    z=Q(m,128);u=4*z/(1+z*z)
    if u>d0: continue
    # q of angle 2*arcsin(2z/(1+z^2)) -- exact unit, chord u
    h=2*z/(1+z*z);c_half=(1-z*z)/(1+z*z)
    shift=(1-2*h*h,2*h*c_half,Q(0),Q(0))
    assert sum(v*v for v in shift)==1
    for _ in range(40):
        p=unit();delta=qp(shift,p)[0]-p[0]
        excess=abs(delta)-s0*(1-p[0])
        if excess>0: assert (excess+s0)**2<=s0*s0+(1+s0)*u*u
        assert abs(delta)<=s0*(1-p[0])+c*u/2
        chord_cases+=1

# Gaussian rational arithmetic for exact spectral pair and exact cyclic endpoint.
class G:
    def __init__(self,r=0,i=0): self.r=Q(r);self.i=Q(i)
    @staticmethod
    def cn(v):return v if isinstance(v,G) else G(v)
    def __add__(self,v):v=G.cn(v);return G(self.r+v.r,self.i+v.i)
    __radd__=__add__
    def __neg__(self):return G(-self.r,-self.i)
    def __sub__(self,v):return self+-G.cn(v)
    def __rsub__(self,v):return G.cn(v)+-self
    def __mul__(self,v):
        v=G.cn(v);return G(self.r*v.r-self.i*v.i,self.r*v.i+self.i*v.r)
    __rmul__=__mul__
    def __truediv__(self,v):v=G.cn(v);n=v.abs2();return self*v.conj()*Q(1,n)
    def __eq__(self,v):v=G.cn(v);return self.r==v.r and self.i==v.i
    def conj(self):return G(self.r,-self.i)
    def abs2(self):return self.r*self.r+self.i*self.i
    def __pow__(self,n):
        if n<0:return G(1)/(self**(-n))
        ans=G(1)
        for _ in range(n):ans*=self
        return ans

def rg():return G(rng.randint(-5,5),rng.randint(-4,4))
pair_cases=0
for N in (2,3,4,5,8,25,73,128):
    for q in (Q(0),Q(1,10),Q(2,3),Q(99,100),Q(1)):
        Dv=(1-q)*(1-q**(N-1));r=q-q**(N-1)
        assert r*r<=N*Dv
        for _ in range(50):
            a,b,f=rg(),rg(),rg()
            s,d=(a+b)/2,(a-b)/2
            direct=(1+q**N)*(a*b.conj()).r-q*a.abs2()-q**(N-1)*b.abs2()
            split=Dv*s.abs2()-(1+q**N+q+q**(N-1))*d.abs2()+2*(q**(N-1)-q)*(s*d.conj()).r
            assert direct==split
            assert direct>=Dv*s.abs2()/2-(4+2*N)*d.abs2()
            assert Dv*f.abs2()<=4*direct+(12+4*N)*((a-f).abs2()+(b-f).abs2())
            pair_cases+=1

def mm(A,B):
    n=len(A);return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def star(A):return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A))]
def plus(*As):return [[sum(A[i][j] for A in As) for j in range(len(As[0]))] for i in range(len(As[0]))]
def times(c,A):return [[c*v for v in row] for row in A]
def traceprod(*ms):
    a=ms[0]
    for m in ms[1:]:a=mm(a,m)
    return tr(a)
# N=4, Fourier hard u=pi/2; phase formula handled without sqrt by
# explicitly using coefficient products in mixed spectral reading.
clock_cases=0;missing_endpoint=0
for _ in range(40):
    n=3;N=4
    vals=[Q(1,2),Q(2,3),Q(3,4)]
    def xp(t):return [[G(vals[i]**t if i==j else 0) for j in range(n)] for i in range(n)]
    L=[[rg() for _ in range(n)] for _ in range(n)];Ls=star(L);X=xp(1)
    S=plus(mm(L,X),mm(X,Ls))
    def cc(A,B,t):return traceprod(xp(N-t),A,xp(t),B)
    def actual(t):
        if t: return traceprod(xp(N-t-1),S,xp(t-1),S)
        return traceprod(xp(N-1),plus(mm(mm(L,L),X),mm(X,mm(Ls,Ls)),times(2,mm(mm(L,X),Ls))))
    for t in range(N):
        shift=(t-1)%N
        assert actual(t)==cc(L,L,t)+cc(Ls,Ls,t)+cc(L,Ls,t+1)+cc(Ls,L,shift)
        clock_cases+=1
    for z in (G(0,1),G(-1),G(0,-1)):
        act=sum(z**(-t)*actual(t) for t in range(N))
        bulk=sum(z**(-t)*(cc(L,L,t)+cc(Ls,Ls,t)+z*cc(L,Ls,t)+z**(-1)*cc(Ls,L,t)) for t in range(N))
        contact=z*(cc(Ls,L,0)-cc(L,Ls,0))
        assert act==bulk+contact
        missing_endpoint+=int(act!=bulk)
assert missing_endpoint>0
print("exact independent checks: quaternion",quat_cases,"recursive degree",degrees,"joint bound",chord_cases,"spectral pair",pair_cases,"clock",clock_cases,"nonzero endpoint countercontrols",missing_endpoint)

# Direct noncommuting Y bridge: use an actual rational positive X=Y*Y
# with rational non-diagonal T=YY*, rather than a scalar example.
bridge_cases=0
for _ in range(44):
    # V real orthogonal rotation, X diag rational square, Y=V sqrt(X).
    h=Q(rng.randint(1,8),rng.randint(2,11));den=1+h*h
    V=[[G((1-h*h)/den),G(-2*h/den)],[G(2*h/den),G((1-h*h)/den)]]
    sv=[Q(2,3),Q(4,5)]
    P=[[G(sv[i] if i==j else 0) for j in range(2)] for i in range(2)]
    invP=[[G(1/sv[i] if i==j else 0) for j in range(2)] for i in range(2)]
    X=mm(P,P);Y=mm(V,P);Ys=star(Y);T=mm(Y,Ys)
    Ysinv=mm(V,invP)
    F=[[rg() for _ in range(2)] for _ in range(2)]
    A=mm(mm(Ysinv,F),Ys);As=star(A)
    assert mm(Ys,A)==mm(F,Ys)
    Rs=plus(mm(A,A),mm(As,As),times(-2,mm(A,As)))
    B=times(Q(1,2),plus(A,As));U=times(Q(1,2),plus(A,times(-1,As)))
    assert Rs==plus(times(4,mm(U,U)),times(2,plus(mm(B,U),times(-1,mm(U,B)))))
    def powm(M,n):
        ans=[[G(int(i==j)) for j in range(len(M))] for i in range(len(M))]
        for _ in range(n):ans=mm(ans,M)
        return ans
    N=rng.choice((2,3,5,8))
    lhs=traceprod(powm(T,N),Rs).r/2
    rhs=traceprod(powm(X,N),F,F).r-traceprod(powm(X,N-1),F,X,star(F)).r
    assert lhs==rhs
    bridge_cases+=1

# Split product-shift matrix element with genuine noncommuting coefficients
# and separate positive ratio weights on two multi-link anchors. Finite
# periodic product fixture here certifies only the exact change-of-variable
# algebra, not the continuous thermal norm bound or spatial decay itself.
def inv2(A):
    d=A[0][0]*A[1][1]-A[0][1]*A[1][0]
    return [[A[1][1]/d,-A[0][1]/d],[-A[1][0]/d,A[0][0]/d]]
def shift(U,s,t):return tuple((u+d)%3 for u,d in zip(U,(*s,*t)))
def sqv(U):
    # Positive square-root Wilson fixture factorizes by separated anchors.
    x,y,z,w=U
    return Q(1+x+2*y)*Q(2+z+w)
def scalarprod(lhs,rhs):
    return sum(lhs[j].conj()*rhs[j] for j in range(len(lhs)))
def mv(A,v):return [sum(a*b for a,b in zip(row,v)) for row in A]
def vf(U):
    x,y,z,w=U
    # Determinant 1 globally, varying even-Fock proxy.
    a=Q(1+x+z,4);b=Q(y+w,5)
    return [[G(1+a*b),G(a)],[G(b),G(1)]]
def Mx(U):
    x,y,*_=U
    return [[G(1+x),G(y,1)],[G(1),G(2-x)]]
def My(U):
    *_,z,w=U
    return [[G(3+w),G(z,1)],[G(2),G(2+z)]]
def eta(U):
    x,y,z,w=U;return [G(1+x+3*z,y),G(2+w+2*y,z)]
def px(U,s):
    V=shift(U,s,(0,0))
    return mm(mm(inv2(vf(U)),Mx(U)),vf(V))
def py(U,t):
    V=shift(U,(0,0),t)
    return mm(mm(star(vf(U)),star(My(V))),star(inv2(vf(V))))
def ap(U,s):return sqv(shift(U,s,(0,0)))/sqv(U)
def bp(U,t):return sqv(U)/sqv(shift(U,(0,0),t))
def coeff(U,s,t):
    return plus(mm(px(U,s),py(shift(U,s,(0,0)),t)),times(-1,mm(py(U,t),px(shift(U,(0,0),t),s))))
split_cases=0
for s,t in product([(1,0),(1,1),(2,0),(0,0)],[(0,1),(2,1),(0,0)]):
    direct=G();transformed=G()
    for U in product(range(3),repeat=4):
        P=shift(U,s,(0,0));Qv=shift(U,(0,0),t);UV=shift(U,s,t)
        ax=times(ap(U,s),px(U,s));by=times(bp(U,t),py(U,t))
        direct+=scalarprod(eta(U),mv(plus(mm(ax,times(bp(P,t),py(P,t))),times(-1,mm(by,times(ap(Qv,s),px(Qv,s))))),eta(UV)))
        Um=shift(U,tuple(-k for k in s),(0,0))
        transformed+=scalarprod([ap(Um,s)*v for v in eta(Um)],mv(coeff(Um,s,t),[bp(U,t)*v for v in eta(Qv)]))
    assert direct==transformed
    split_cases+=1
print("exact bridge",bridge_cases,"multi-link split commutator",split_cases)
# Why a uniform O(1) replacement of the N-loss is false for this
# non-Hermitian surrogate: choose real d so that its mixed term exactly
# cancels the Hermitian contribution. Then D' is negative but D/error grows.
for N in (32,64,128,256):
    q=1-Q(1,N*N)
    Dv=(1-q)*(1-q**(N-1));r=q-q**(N-1)
    d=Dv/(2*r);s=Q(1)
    direct=Dv*s*s-(1+q**N+q+q**(N-1))*d*d-2*r*s*d
    err=2*d*d
    assert direct<0 and Dv>Q(N,2)*err
print("exact linear-N loss witnesses",4)
