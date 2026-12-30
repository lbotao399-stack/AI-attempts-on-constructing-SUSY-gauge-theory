"""Exact finite checks of the response lemmas. No sampling of gauge integrals."""
from fractions import Fraction as R
from itertools import product
from sympy import Matrix, Rational, diag, eye, zeros

t = R(1,8)
b = R(1,4)


def rot(i, j, slope):
    a = Rational(1-slope**2, 1+slope**2)
    v = Rational(2*slope, 1+slope**2)
    O = eye(4)
    O[i,i] = O[j,j] = a
    O[i,j] = -v
    O[j,i] = v
    assert O.T*O == eye(4)
    return O


def positive_loss(xs, ys, l):
    cuts = sorted({R(0), R(1)} | {max(R(0), 1-(a/t)**2) for a in xs+ys})
    out = R(0)
    for u,v in zip(cuts,cuts[1:]):
        loss = sum(1 for a in xs if 1-(a/t)**2 > u)
        loss -= sum(1 for a in ys if 1-(a/t)**2 > u)
        out += max(loss, 0)*(v**l-u**l)
    return out


def check(xs, ys, V):
    # Both admissible bases here have two low slots followed by two high.
    X, Y = diag(*xs), V*diag(*ys)*V.T
    assert max(xs[:2]) < b < min(xs[2:])
    for i in (0,1):
        B = Y.copy()
        for j in (2,3):
            if abs(B[j,j]) < b/2:
                B[j,j] = b/2
        if i:
            B[0,0] += R(1,16)
        q = (Y-B).rank()
        assert i <= q <= i+2
        H = B-X
        A, F = B[:2,:2], B[2:,2:]
        assert F.det() != 0
        C = B[2:,:2]
        E = A-C.T*F.inv()*C
        Z = E-X[:2,:2]
        assert Z.is_diagonal()
        W = eye(2).col_join(-F.inv()*C)
        assert B*W == E.col_join(zeros(2))
        assert W.T*W-eye(2) == C.T*F.inv()**2*C
        val = q + sum(min(1, 2*abs(z)/t) for z in Z.diagonal())
        for l in (1,2):
            assert positive_loss(xs, ys, l) <= l*val
        # Symmetric case of (W5)
        assert F.is_diagonal()
        G = max(1/abs(z) for z in F.diagonal())
        assert sum(abs(z) for z in Z.diagonal()) <= (
            sum(abs(z) for z in H[:2,:2].diagonal()) +
            G*(C.T*C).trace())
    return 1


spectrum = [(R(0), t/4, R(1,2), R(3,4)),
            (t, t, R(1,2), R(3,4)),
            (t/3, 3*t/2, R(3,4), R(1)),
            (R(0), R(0), R(1), R(1))]
n = 0
for x, y, s in product(spectrum,spectrum,[0, R(1,32), R(1,4), R(1,2), 1]):
    O = rot(0,2,s)*rot(1,3,s*R(1,2))
    n += check(x,y,O) + check(y,x,O.T)
print("Schur response with rank splitting, ties and exact zeros", n)

# Each slot represents one Kramers doublet. A common spatial bin carries
# weighted conditional laws with different positive hard factors.
tot = 0
for p in [R(1,4),R(1,2),R(9,10)]:
    weights = [p*R(1,3),p*R(2,3),(1-p)*R(5,6),(1-p)*R(1,6)]
    for x in [R(0),R(1,4),R(1,2),R(3,4),R(1)]:
        u = [sum(min(x,max(0,1-(v/t)**2)) for v in s) for s in spectrum]
        ave = sum(w*z for w,z in zip(weights,u))
        var = sum(w*(z-ave)**2 for w,z in zip(weights,u))
        intra = inter = R(0)
        for ids in [(0,1),(2,3)]:
            mass = sum(weights[i] for i in ids)
            m = sum(weights[i]*u[i] for i in ids)/mass
            intra += sum(weights[i]*weights[j]*(u[i]-u[j])**2
                         for i,j in product(ids,ids))/(2*mass)
            inter += mass*(m-ave)**2
        assert intra + inter == var
        tot += 1
print("Weighted conditional variance decompositions", tot)

# Jensen upper bound for the TV cost on actual finite weighted bins.
ct = 0
for c in product([R(1,8), R(1,3), R(3,4), R(1)], repeat=3):
    pure = [R(1,2), R(1,5), R(3,10)]
    mean = sum(x*y for x,y in zip(pure,c))
    tilted = [x*y/mean for x,y in zip(pure,c)]
    tv = sum(abs(x-y) for x,y in zip(pure,tilted))/2
    assert tv == sum(x*max(0,1-mean/y) for x,y in zip(tilted,c))
    assert tv <= sum(tilted[i]*pure[j]*max(0,1-c[j]/c[i])
                     for i,j in product(range(3),repeat=2))
    ct += 1
print("Conditional weighted TV inequalities", ct)
# Covariance with the sum of separate exterior projections in (M6)
fields = list(product(range(2),repeat=3))
tests = 0
for seed in range(12):
    def weight(u):
        a,b,c = u
        return R(1+((seed+5)*(a+2*b+4*c)+a*b+2*b*c+c*a)%17)
    def average(f):
        return sum(weight(u)*f(u) for u in fields)/sum(map(weight,fields))
    def ex(f,i,u):
        pair = [u,u[:i]+(1-u[i],)+u[i+1:]]
        return sum(weight(v)*f(v) for v in pair)/sum(map(weight,pair))
    def cov(f,g):
        return average(lambda u:f(u)*g(u))-average(f)*average(g)
    Y = lambda u:R(1+sum(u)**2)
    rows = [lambda u,i=i:R(u[i]*(1+u[i-1]),2+i) for i in range(3)]
    Z = lambda u:sum(f(u) for f in rows)
    U = lambda u:Y(u)+Z(u)
    P = lambda u:sum(ex(f,i,u) for i,f in enumerate(rows))
    rem = lambda u:sum(f(u)*(U(u)-ex(U,i,u)) for i,f in enumerate(rows))
    assert cov(Y,Z)+cov(Z,Z) == cov(U,P)+average(rem)
    tests += 1
print("Exterior projection covariance identities", tests)
