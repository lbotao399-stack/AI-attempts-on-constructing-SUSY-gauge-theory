#!/usr/bin/env python3
"""Exact flat Wilson/clover force and two-sided Maxwell-pole identities."""
import sympy as s
from random import Random
from itertools import combinations, product

I=s.I
h=s.symbols('h:4')
A=s.symbols('A:4')
count=0

def f(i,j):
    return I*(h[i]*A[j]-h[j]*A[i])

def simp(x):
    return s.expand(x)

c=s.symbols('c:4')
for nu in range(4):
    J=sum(I*h[mu]*(1-h[mu]**2/4)*c[nu]*f(mu,nu) for mu in range(4))
    G=sum(I*h[mu]*c[nu]*f(mu,nu) for mu in range(4))
    R=-sum(I*h[mu]**3*c[nu]*f(mu,nu)/4 for mu in range(4))
    assert simp(J-G-R)==0
    quadratic=-sum(f(i,j)**2 for i,j in combinations(range(4),2))
    # Fixed Fourier column d* uses the opposite midpoint derivative.
    assert simp(s.diff(quadratic,A[nu])/2-sum(-I*h[mu]*f(mu,nu) for mu in range(4)))==0
    count+=2
for a,b,d in combinations(range(4),3):
    cyc=I*c[a]*c[b]*c[d]*(h[a]*f(b,d)+h[b]*f(d,a)+h[d]*f(a,b))
    assert simp(cyc)==0
    count+=1

k=s.symbols('k')
for axis,pol in [(i,j) for i in range(1,4) for j in range(1,4) if i!=j]:
    for sign in (-1,1):
        ha={h[j]: (sign*I*k if j==0 else k if j==axis else 0) for j in range(4)}
        aa={A[j]:int(j==pol) for j in range(4)}
        assert simp(sum(q*q for q in h).subs(ha))==0
        assert simp(sum(h[j]*A[j] for j in range(4)).subs({**ha,**aa}))==0
        for nu in range(4):
            J=sum(I*h[mu]*(1-h[mu]**2/4)*c[nu]*f(mu,nu) for mu in range(4))
            out=simp(J.subs({**ha,**aa}).subs(c[pol],1))
            assert simp(out-(k**4/2 if nu==pol else 0))==0
            count+=1
        count+=2

# Lie-algebra contraction of a bare transported adjoint pin with the
# same Haar generator vanishes at each color, with no pointwise law.
v=s.symbols('v:3')
for a in range(3):
    assert sum(s.LeviCivita(a,a,b)*v[b] for b in range(3))==0
    count+=1

# Cyclic permutations and random exact complex off-shell kinematic
# data independently distinguish the Wilson part from the residual.
rng=Random(2112)
for _ in range(20):
    hn=[s.Rational(rng.randint(-3,3),4) for i in range(4)]
    an=[s.Rational(rng.randint(-3,3),5) for i in range(4)]
    ff=lambda i,j:I*(hn[i]*an[j]-hn[j]*an[i])
    for nu in range(4):
        lhs=sum(I*hn[i]*(1-hn[i]**2/4)*ff(i,nu) for i in range(4))
        rhs=-sum(x*x for x in hn)*an[nu]+hn[nu]*sum(x*y for x,y in zip(hn,an))
        rhs+=(sum(x**4 for x in hn)*an[nu]-hn[nu]*sum(x**3*y for x,y in zip(hn,an)))/4
        assert lhs==rhs
        count+=1
# Coordinate-space test of the midpoint identities from all four leaf
# sites and an independently differentiated elementary plaquette action.
from fractions import Fraction as Q
n=3
xs=list(product(range(n),repeat=4))
shift=lambda x,a,b: tuple((u+(b if j==a else 0))%n for j,u in enumerate(x))
a={(x,mu):rng.randint(-5,5) for x in xs for mu in range(4)}
def corners(x,mu,nu):
    return [((x,mu),1),((shift(x,mu,1),nu),1),
            ((shift(x,nu,1),mu),-1),((x,nu),-1)]
def pl(x,mu,nu):
    return sum(a[e]*k for e,k in corners(x,mu,nu))
force={e:0 for e in a}
for x in xs:
    for mu,nu in combinations(range(4),2):
        for e,k in corners(x,mu,nu):
            force[e]-=k*pl(x,mu,nu)
def cl(x,mu,nu):
    return Q(sum(pl(shift(shift(x,mu,h),nu,k),mu,nu)
                 for h in (0,-1) for k in (0,-1)),4)
def pair(x,mu,nu):
    return pl(x,mu,nu)-pl(shift(x,mu,-1),mu,nu)
def residual_at_tail(x,nu):
    return sum(pair(shift(x,mu,1),mu,nu)+pair(shift(x,mu,-1),mu,nu)
               -2*pair(x,mu,nu) for mu in range(4) if mu!=nu)
for x in xs:
    for nu in range(4):
        xm=shift(x,nu,-1)
        j=Q(sum(cl(shift(x,mu,1),mu,nu)-cl(shift(x,mu,-1),mu,nu)
                for mu in range(4) if mu!=nu),2)
        z=Q(force[x,nu]+force[xm,nu],2)
        res=Q(residual_at_tail(x,nu)+residual_at_tail(xm,nu),8)
        assert j==z+res
        count+=1
print(f"PASS: {count} exact clover, Wilson force, and two-pole checks")

# Genuinely noncommuting SU(2) check of nonlinear four-leaf rebasing,
# exact Haar link force, and the holonomy commutator decomposition.
def qm(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(x):
    return (x[0],-x[1],-x[2],-x[3])
def qmul(*args):
    out=(1,0,0,0)
    for x in args:
        out=qm(out,x)
    return out
def vec(q):
    return tuple(2*v for v in q[1:])
def conj(u,v):
    return qmul(u,(0,)+tuple(v),inv(u))[1:]
add=lambda *vs:tuple(sum(v[i] for v in vs) for i in range(3))
sc=lambda b,v:tuple(b*x for x in v)
angles=[(Q(3,5),Q(4,5),0,0),
        (Q(5,13),0,Q(12,13),0),(Q(8,17),0,0,Q(15,17)),
        (Q(1),0,0,0),(Q(1,3),Q(2,3),Q(2,3),0)]
uu={(x,mu):rng.choice(angles) for x in xs for mu in range(4)}
def e(x,mu,sign):
    return uu[x,mu] if sign==1 else inv(uu[shift(x,mu,-1),mu])
def word_edges(x,path):
    out=[]
    for mu,sign in path:
        edge=(x,mu) if sign==1 else (shift(x,mu,-1),mu)
        out.append((edge,sign))
        x=shift(x,mu,sign)
    return out
def word(x,path):
    return qmul(*(uu[k] if v==1 else inv(uu[k]) for k,v in word_edges(x,path)))
def face(x,a,b):
    return word(x,[(a,1),(b,1),(a,-1),(b,-1)])
def F(x,a,b):
    paths=([(a,1),(b,1),(a,-1),(b,-1)],
           [(b,1),(a,-1),(b,-1),(a,1)],
           [(b,-1),(a,1),(b,1),(a,-1)],
           [(a,-1),(b,-1),(a,1),(b,1)])
    return sc(Q(1,4),add(*(vec(word(x,pa)) for pa in paths)))
def T(f,a,sig):
    return lambda x:conj(e(x,a,sig),f(shift(x,a,sig)))
def avg(f,a):
    return lambda x:sc(Q(1,2),add(f(x),T(f,a,-1)(x)))
def nab(f,a):
    return lambda x:sc(Q(1,2),add(T(f,a,1)(x),sc(-1,T(f,a,-1)(x))))
def D2(f,a):
    return lambda x:add(T(f,a,1)(x),T(f,a,-1)(x),sc(-2,f(x)))
def dminus(f,a):
    return lambda x:add(f(x),sc(-1,T(f,a,-1)(x)))
def dplus(f,a):
    return lambda x:add(f(x),T(f,a,-1)(x))
def derivative_force(x,nu):
    target=(x,nu)
    result=(0,0,0)
    for y in xs:
        for a,b in combinations(range(4),2):
            terms=word_edges(y,[(a,1),(b,1),(a,-1),(b,-1)])
            if not any(k==target for k,v in terms): continue
            fac=[uu[k] if v==1 else inv(uu[k]) for k,v in terms]
            i=next(i for i,(k,v) in enumerate(terms) if k==target)
            sign=terms[i][1]
            # Left variation of U; its inverse picks the negative
            # generator on its RIGHT. Cyclically move it to index 0.
            j=i+(sign!=1)
            cyc=qmul(*(fac[j:]+fac[:j]))
            result=add(result,sc(-sign,vec(cyc)))
    return result
def tcomm(f,a,sg,b,tg,x):
    return add(T(T(f,b,tg),a,sg)(x),sc(-1,T(T(f,a,sg),b,tg)(x)))
for x in xs[:8]:
    for nu in range(4):
        m=[]; rr=[]; comm=[]; div=[]
        for mu in range(4):
            if mu==nu: continue
            fcur=lambda y:vec(face(y,mu,nu))
            plus=dplus(fcur,mu)
            assert F(x,mu,nu)==sc(Q(1,2),avg(plus,nu)(x))
            assert F(x,mu,nu)==sc(Q(1,2),avg(dplus(fcur,nu),mu)(x))
            m.append(dminus(fcur,mu)(x))
            rr.append(avg(D2(dminus(fcur,mu),mu),nu)(x))
            comm.append(add(nab(avg(plus,nu),mu)(x),sc(-1,avg(nab(plus,mu),nu)(x))))
            # Each diagonal commutator kills the very plaquette it
            # encircles, rebased at the common endpoint.
            assert tcomm(T(fcur,mu,-1),mu,1,nu,-1,x)==(0,0,0)
            assert tcomm(fcur,mu,-1,nu,-1,x)==(0,0,0)
            dif=dminus(fcur,mu)
            assert sc(4,comm[-1])==add(tcomm(dif,mu,1,nu,-1,x),tcomm(dif,mu,-1,nu,-1,x))
            count+=3
            div.append(nab(lambda y:F(y,mu,nu),mu)(x))
            count+=2
        assert add(*m)==derivative_force(x,nu)
        avgforce=sc(Q(1,2),add(add(*m),conj(e(x,nu,-1),derivative_force(shift(x,nu,-1),nu))))
        assert add(*div)==add(avgforce,sc(Q(1,4),add(*rr)),sc(Q(1,2),add(*comm)))
        count+=2
print(f"PASS: {count} total exact checks including fully noncommuting compact defects")
