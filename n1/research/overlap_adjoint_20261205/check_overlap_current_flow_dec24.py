"""Finite exact controls for the original-current calculation in issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
These matrix, exponent and geometry checks do not prove analytic estimates.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

from sympy import I, Matrix, Rational, cancel, eye, log, symbols, zeros


counts = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError((label, counts[label]))
    counts[label] += 1


def equal(x, y):
    return (x - y).applyfunc(cancel) == zeros(x.rows, x.cols)


def derivatives():
    # Expand in a direction with nonzero second derivatives in both inputs.
    # Solve A(t)G(t) = 1 twice, then vary the six ordered factors.
    x = symbols("x", real=True)
    a = Matrix([[2, 1-I], [1+I, -1]])
    b = Matrix([[1, 2], [2, -3]])
    c = Matrix([[4, -I], [I, 1]])
    f = Matrix([3, 2*I])
    k = Matrix([-1+I, 2])
    l = Matrix([2*I, -3])
    check("variation order matters", a*b != b*a and b*c != c*b)
    for h in (1, 2, 8):
        m = a+x*b+x**2*c/2
        p = f+x*k+x**2*l/2
        # Independent rational function before taking derivatives.
        target = (eye(2)+h**2*m*m).inv()**3*p
        jets = [target.diff(x, j).subs(x, 0) for j in range(3)]
        for signs in ((1, 1, 1, -1, -1, -1),
                      (1, -1, 1, -1, 1, -1),
                      (-1, 1, 1, -1, -1, 1)):
            y, u, v = f, k, l
            for s in signs[::-1]:
                g = (a+s*I*eye(2)/h).inv()
                dg = -g*b*g
                ddg = 2*g*b*g*b*g-g*c*g
                y, u, v = [(w/h).applyfunc(cancel) for w in
                           (g*y, dg*y+g*u, ddg*y+2*dg*u+g*v)]
            for j, w in enumerate((y, u, v)):
                check("ordered derivative " + str(j), equal(w, jets[j]))
        h1 = (eye(2)+h**2*a*a/4).inv()
        h2 = (eye(2)+h**2*a*a).inv()
        check("adjacent length identity", equal(
            ((eye(2)+3*h2)/4)**3*h1**3, h2**3))


def contractions():
    # Mix the orthonormal input axes between sites and colors. Pair
    # cross products with the same Gaussian input on the two factors.
    n = 12
    w = Matrix([1, 0, 1, 3, -2, 4, -5, 6, 1, 7, 2, -3])
    orth = eye(n)-2*w*w.T/w.dot(w)
    check("common axes", orth*orth.T == eye(n))
    for h in (1, 3, 7):
        flow = Matrix([[h, 1, -2, 3], [1, 2, h, -1],
                       [1, 1, 1, -1], [0, h, -1, -2]]) / (h+1)
        curl = Matrix([[1, -1, 0, 0], [0, 1, -1, 0],
                       [0, 0, 1, -1], [-1, 0, 0, 1]])
        inv = (eye(4)+h**2*curl.T*curl).inv()
        for i, j in product(range(4), repeat=2):
            for op in (flow, inv*curl*flow):
                terms = []
                for u in range(n):
                    z = Matrix(4, 3, list(orth[:, u]))
                    v = (flow*z).row(i).T
                    y = (op*z).row(j).T
                    terms.append(v.cross(y))
                check("flat color contraction", sum(terms, zeros(3, 1)) == zeros(3, 1))
                if i != j and op == flow:
                    check("nonzero before tracing", any(x != zeros(3, 1) for x in terms))


def mass_and_height():
    x, y = symbols("x y", positive=True)
    b = y*y/(x+y*y)
    f = (log(x+y*y)-b-b*b/2)/4
    check("height derivative", cancel(y*f.diff(y)-b**3/2) == 0)
    check("singular square derivative", cancel(f.diff(x)-(1+b+b*b)/(4*(x+y*y))) == 0)
    for i, h, z0 in product(range(25), (2, 4, 8, 16, 32, 128), range(9)):
        m = Q(i, 24)
        y = (1+Q(z0, 8))/h
        d = 1
        if m != 1:
            z2 = (m*m+y*y)/(1-m*m)
            while d*d*z2 < 1:
                d *= 2
            if z2 <= Q(1, 4):
                check("short mass length", d <= h and 1 <= d*d*z2 <= 4)
                check("band weight", (y*y/(m*m+y*y))**3 <= 125*Q(d, h)**6)
            else:
                check("fixed contour margin", m*m+y*y >= Q(1, 5))
        for u in (Q(0), Q(1, 121), Q(1, 2), Q(1)):
            a = m*m+(1-m*m)*u
            check("ordered mass", 1 >= a >= max(u, m*m))
            band = (y*y/(a+y*y))**3
            check("band sign", 0 < band <= (y*y/(u+y*y))**3)
            if m != 1:
                check("mass splitting", band == (y*y/(m*m+y*y)*z2/(u+z2))**3)
            else:
                check("unit mass", band == (y*y/(1+y*y))**3)
            check("projection majorant", u*h*h > 1 or (1+h*h*u)**(-3) >= Q(1, 8))
            check("contraction", ((1+h*h*u/4)/(1+h*h*u))**3 <= 1)


def saturated_slots():
    # Compare the squares of half products. The floored deletion
    # test uses all ranks and includes singular lists.
    for n in range(1, 7):
        for xs in product((Q(0), Q(1, 13), Q(1, 2), Q(1)), repeat=n):
            slots = sorted(xs)
            s = Q(1, 8)
            floor = prod(max(z, s) for z in slots)
            for k in range(n+1):
                cut = prod(slots[k:])
                check("slot deletion", s**k*cut <= floor)
                check("saturation threshold", (cut > 0) == (k >= slots.count(0)))
    check("two-row zero", prod([0]*4+[1, 1, 1, 1]) == 0
          and prod(([0]*4+[1, 1, 1, 1])[2:]) == 0)
    check("four-row surviving", prod(([0]*4+[1, 1, 1, 1])[4:]) == 1)


def lengths():
    # Affine powers of beta. h=beta^u, R=beta^v.
    eta = Q(1, 10**8)
    check("old ball loses", Q(1, 2)+Q(5, 8)-1 == Q(1, 8))
    check("correct ball", Q(1, 2)+Q(5, 8) == Q(9, 8))
    check("tilted error", -4*Q(19, 25) < -3-3*eta < -3-2*eta < -3-eta)
    for j in range(65):
        u = Q(j, 128)
        for k in range(33):
            v = u*(1+Q(k, 96))
            check("smoothing", v <= Q(2, 3) < Q(4, 5))
            check("displacement", -1+Q(9, 50000)+3*v/2-u < 0)
            check("long variance", -4*u <= -3*v)
            check("early mixed square", -1-2*u <= -4*u)
            check("second drift", -1+3*v/4 <= Q(1, 2)-2*u)
            check("second heat gain", -Q(3, 2)+v/2 <= -1-v/4)
            check("initial failure", -3-eta+2*u <= -4*u)
            check("later failure", -3-eta+v <= -4*u)
            check("unit terminal", -2-eta <= -4*u)
            check("unit box clearance", 9*3**k+9*3**k < 40*3**k)
    check("without short flow", -1+Q(2, 3) > Q(1, 2)-2*Q(1, 2))
    for i in range(1, 32):
        s = Q(i, 16)
        check("bottom cost", -2+(2-s) == -s < 0)


if __name__ == "__main__":
    derivatives()
    contractions()
    mass_and_height()
    saturated_slots()
    lengths()
    print(dict(counts))
    print("Total exact checks", sum(counts.values()))
