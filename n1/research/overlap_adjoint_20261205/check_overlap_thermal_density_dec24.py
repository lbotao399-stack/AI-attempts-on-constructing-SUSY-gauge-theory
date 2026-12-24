"""Finite calculations for the thermal pressure, Issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Test the identities and powers on the stated finite grids.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from sympy import I, Matrix, Rational, diag, eye, simplify, symbols, zeros

counts = Counter()
rng = Random(3051224)


def check(tag, valid):
    if not valid:
        raise AssertionError((tag, counts[tag]))
    counts[tag] += 1


def matrix(n, m):
    return Matrix(n, m, lambda i, j: rng.randrange(-3, 4))


def rectangular():
    def hermitian_resolvent(a, t):
        return (a+I*t*eye(a.rows))*(a*a+t*t*eye(a.rows)).inv()

    # Two real free copies per physical coordinate. The mixing changes
    # with the site. The free hopping part includes a signed seam.
    for n, seam in product(range(2, 7), (-1, 1)):
        f = zeros(n, 2*n)
        for i in range(n):
            x = Rational(i+1, n+2)
            f[i, i], f[i, n+i] = (1-x*x)/(1+x*x), 2*x/(1+x*x)
        check("coisometry", f*f.T == eye(n))
        check("proper row space", f.T*f != eye(2*n))
        s = zeros(n)
        for i in range(n):
            s[i, (i+1) % n] = 1 if i+1 < n else seam
        a0 = 2*eye(n)-s-s.T
        af = diag(a0, a0)
        b = matrix(n, n)
        b[:, 0] = zeros(n, 1)
        a = b.T*b
        e = a*f-f*af
        for t in (Rational(1, 3), Rational(2, 7), -Rational(1, 11)):
            g = hermitian_resolvent(a, t).expand()
            gf = hermitian_resolvent(af, t).expand()
            l = (e*gf).expand()
            u, v = (t*g).expand(), (t*gf).expand()
            check("rectangular inverse", (u*f-f*v+u*l).expand().is_zero_matrix)
            check("second iteration",
                  (u*u*f-f*v*v+u*l*v+u*u*l).expand().is_zero_matrix)
            check("compressed inverse",
                  (g-f*gf*f.T+g*l*f.T).expand().is_zero_matrix)
            # The observation is generally noncommuting and may use the field.
            j = diag(*(Rational(int(a[k, k]) % 4, 3) for k in range(n)))
            projected = (u*u*f).expand()
            lhs = (j*projected*projected.H).trace()
            rhs = t**4*(j*(a*a+t*t*eye(n)).inv()**2).trace()
            check("weighted trace", (lhs-rhs).expand() == 0)
            check("all zeros retained", (u*u*u.H*u.H)[0, 0].expand() == 1)
    for n in range(1, 8):
        for k in range(1, n+1):
            x = matrix(k, n)
            y = matrix(n, n)
            b, c = x.T*x, y.T*y
            check("fourth moment", ((b*c)**2).trace() <= (b**2*c**2).trace())


def heights():
    x, t = symbols("x t", positive=True)
    from sympy import diff, log
    filtered = (2*log(x*x+t*t)-log(x*x+2*t*t))/4
    check("height derivative",
          simplify(t*diff(filtered, t)-t**4/((x*x+t*t)*(x*x+2*t*t))) == 0)
    for x, t in product(range(18), (Q(j, 97) for j in range(1, 98))):
        def power(h):
            return h**4/(x*x+h*h)**2
        value = t**4/((x*x+t*t)*(x*x+2*t*t))
        check("monotone", 0 <= value <= power(t) <= power(3*t) <= 1)
        check("two heights", power(t)/2 <= value)
        if t <= Q(1, 5):
            check("low height", value <= power(Q(1, 5)))


def cubic():
    # A nontrivial antisymmetric invariant on three *different* bond labels.
    # Unknowns are column vectors of three true color components.
    def polar(a, b, c):
        return sum(Matrix.vstack(u[0, :], v[1, :], w[2, :]).det()
                   for u, v, w in ((a, b, c), (a, c, b), (b, a, c),
                                   (b, c, a), (c, a, b), (c, b, a)))/6

    for _ in range(70):
        x, y = matrix(3, 3), matrix(3, 3)
        z = x-y
        check("trilinear telescope",
              polar(x, x, x)-polar(y, y, y) ==
              polar(z, x, x)+polar(y, z, x)+polar(y, y, z))
        for i in range(3):
            v = eye(3)[i, :]
            c, d = matrix(3, 1)*v, matrix(3, 1)*v
            check("scalar color slots", polar(c, d, x) == 0)
            check("all positions", polar(y, c, d) == polar(d, x, c) == 0)
            check("conjugation", v.dot(v.cross(x[1, :])) == 0)
    # One ordered plaquette. Differentiate in the velocity before
    # collecting the z coefficients, through the first noncommuting order.
    pauli = (Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]),
             Matrix([[1, 0], [0, -1]]))
    gens = [-I*s for s in pauli]

    def element(x):
        return sum((x[j]*gens[j] for j in range(3)), zeros(2))

    def jet_mul(a, b):
        return [sum((a[j]*b[i-j] for j in range(i+1)), zeros(2))
                for i in range(4)]

    def jet(x):
        return [eye(2), x, x*x/2, x*x*x/6]

    nonzero = 0
    for _ in range(18):
        x, z = matrix(4, 3), matrix(4, 3)
        sgn = Matrix([[1, 1, -1, -1]])
        value = [eye(2), zeros(2), zeros(2), zeros(2)]
        derivative = [zeros(2) for _ in range(4)]
        for j in range(4):
            step = jet(sgn[j]*element(x[j, :]))
            tangent = [zeros(2), element(z[j, :]), zeros(2), zeros(2)]
            dstep = (jet_mul(tangent, step) if sgn[j] > 0
                     else [-p for p in jet_mul(step, tangent)])
            derivative = [p+q for p, q in zip(jet_mul(derivative, step),
                                               jet_mul(value, dstep))]
            value = jet_mul(value, step)
        check("curl coefficient", simplify(-derivative[2].trace()/2) ==
              (sgn*x).dot(sgn*z))
        check("constant derivative", derivative[0].trace() == derivative[1].trace() == 0)
        nonzero += int(simplify(derivative[3].trace()) != 0)
    check("genuine cubic cases", nonzero > 0)


def grad_and_curl():
    for n, dim in ((2, 2), (3, 2), (2, 3), (2, 4)):
        sites = list(product(range(n), repeat=dim))
        m = len(sites)
        s = []
        for mu in range(dim):
            d = -eye(m)
            for j, x in enumerate(sites):
                y = list(x)
                y[mu] = (y[mu]+1) % n
                d[j, sites.index(tuple(y))] += 1
            s.append(d)
        grad = Matrix.vstack(*s)
        curl = Matrix.vstack(*(Matrix.hstack(
            *(s[i] if k == j else -s[j] if k == i else zeros(m)
              for k in range(dim))) for i, j in combinations(range(dim), 2)))
        lap = grad.T*grad
        check("gradient killed", (curl*grad).is_zero_matrix)
        check("Hodge identity", curl.T*curl+grad*grad.T == diag(*([lap]*dim)))
        # Exact commuting low passes preserving the constant.
        x = matrix(dim*m, 3)
        g = [zeros(m)] + [(lap+Rational(1, h)*eye(m)).inv() for h in (2, 4, 8)]
        p = [eye(m)-u*lap for u in g]
        gl = [diag(*([u]*dim)) for u in g]
        low = diag(*([p[-1]]*dim))*x
        series = [(gl[-1]-u)*curl.T*curl*x+low for u in gl]
        check("short gradient", series[0] == x-grad*g[-1]*grad.T*x)
        check("final low", series[-1] == low)
        for i in range(3):
            r = matrix(dim*m, 3)
            k = gl[i+1]-gl[i]
            change = series[i]-series[i+1]
            check("band increment", change == k*curl.T*curl*x)
            check("ordered pairing", (change.T*r).trace() == ((curl*x).T*curl*k*r).trace())


def refinement():
    target = {}
    for step in (3, 6, 9, 18):
        n = 8*step
        coarse, fine = range(0, n, step), range(0, n, step//3)

        def hat(d, x, y):
            return max(Q(0), 1-Q(min((x-y) % n, (y-x) % n), d))

        for x in range(n):
            check("site partition", sum(hat(step, x, z) for z in coarse) == 1)
            ff = [(z, hat(step//3, x, z)) for z in fine if hat(step//3, x, z)]
            for z in coarse:
                check("interpolation", hat(step, x, z) ==
                      sum(hat(step, z, u)*v for u, v in ff))
    # Evaluate the exact recursive weights, including a nonbinary
    # transition, and compare (4) of the selection proof at every site.
    n = 162
    levels = [27, 9, 3, 1]
    incoming = dict.fromkeys(range(0, n, levels[0]), Q(1))
    theta = {}
    for d in levels:
        reject = {}
        for z, w in incoming.items():
            theta[d, z] = Q(rng.randrange(6), 5)
            reject[z] = w*(1-theta[d, z])
        for x in range(n):
            mass = sum(v*hat(d, x, z) for z, v in incoming.items())
            passed = sum(v*theta[d, z]*hat(d, x, z) for z, v in incoming.items())
            left = sum(v*hat(d, x, z) for z, v in reject.items())
            check("split", 0 <= left <= mass <= 1 and mass == passed+left)
            if d == levels[0]:
                check("initial weight", mass == 1)
                target[x] = [Q(), Q(1), Q()]
            total, prev, read = target[x]
            check("preserved weight", mass == prev)
            t = Q((2*x+1)**2+7, d*d+1)
            read += t*passed
            if d != levels[-1]:
                read += left*(t-Q((2*x+1)**2+7, (d//3)**2+1))
            else:
                read += t*left
            target[x] = [total+passed, left, read]
        if d > 1:
            incoming = {u: sum(v*hat(d, u, z) for z, v in reject.items())
                        for u in range(0, n, d//3)}
    for x, (total, last, read) in target.items():
        check("all accepted and remainder", total+last == 1)
        check("height telescope", read == Q((2*x+1)**2+7, levels[0]**2+1))


def powers():
    top, bottom, r = Q(2, 5), Q(6, 25), Q(1, 5)
    check("scale separation", bottom-r == Q(1, 25))
    check("selection cost", -1+top/2+4*(top-bottom) == -Q(4, 25))
    check("last rejection", 4*bottom-1 == -Q(1, 25))
    check("Taylor radius", top < Q(1, 2))
    for exponent in (-2+r, -2+top/2, -1-2*top, -Q(3, 2)-3*r/2):
        check("balanced cost", exponent == -Q(9, 5))
    rho = (Q(9, 5)+1)/4
    check("count", rho == Q(7, 10) and 4*rho > Q(8, 3) and 3*rho > 2)
    check("test height", rho-Q(17, 25) == Q(1, 50))
    check("response scale", 4*rho-Q(9, 10) == 4*Q(19, 40) == Q(19, 10))
    check("buffer cost", 3*Q(19, 40) == Q(57, 40))


if __name__ == "__main__":
    rectangular()
    heights()
    cubic()
    grad_and_curl()
    refinement()
    powers()
    for tag, value in sorted(counts.items()):
        print(f"{tag}: {value}")
    print(f"PASS {sum(counts.values())} exact checks")
