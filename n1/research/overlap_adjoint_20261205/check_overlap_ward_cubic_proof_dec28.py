"""Issue 305. Adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 /root.

Exact algebra and quadrature error for overlap_ward_cubic_integral_dec28.md.
Run with Python 3.13 and SymPy 1.14, separately from the C++ grid enclosure.
"""
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import comb, prod

import sympy as sp
from sympy.physics.matrices import msigma


def check(statement):
    if not statement:
        raise ArithmeticError("failed certificate")


def multiplicities():
    result = [0]*4
    order = 0
    for p in permutations(range(4)):
        parity = (-1)**sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4))
        for signs in product((-1, 1), repeat=4):
            if prod(signs) != parity:
                continue
            order += 1
            r = sp.zeros(4)
            for i in range(4):
                r[p[i], i] = signs[i]
            t, u, v = (sp.trace(r**j) for j in range(1, 4))
            source = t*(t*t-u-4)/4
            for k, target in enumerate((1, t, (t*t+u)/2, (t**3+3*t*u+2*v)/6)):
                result[k] += source*target
    check(order == 192 and result == [0, 0, 0, order])
    print("proper signed permutations", order, "character sums", result)


def polynomials(q, u, w, b):
    r = -15*u[0]*b[0]**2*b[1]+3*w*q[0]*b[0]*b[1]+6*w*u[0]*b[0]-w*w*q[0]
    t0 = r+2*q[0]*w*(3*b[0]*b[1]-w)+w*w*b[1]
    t1 = u[1]*r+q[1]*w*(3*u[0]*b[0]**2-w*q[0]*b[0])
    return r, t0, t1


def numerator(h, u, r, t0, t1):
    # X times the P of the comparison note, collected by the last two axes.
    xp = (2*(h[2]*u[3]+h[3]*u[2]-h[0]*u[1]-h[1]*u[0])
          +(h[1]-h[0])*(u[2]+u[3])+(h[2]+h[3])*(u[1]-u[0]))
    return (2*(h[2]+h[3])*u[0]*u[1]*t0
            - ((h[0]+h[3])*u[2]+(h[0]+h[2])*u[3])*u[1]*r+xp*t1)


def derivatives():
    # Differentiate the entire Fourier vector before parity projection.
    s, q = sp.symbols("s:4"), sp.symbols("q:4")
    a = [1-x for x in q]
    b = [sum(a)-x for x in a]
    w = 1+sum(x*y for x, y in zip(a, b))
    r, t0, t1 = polynomials(q, [x*x for x in s], w, b)
    target = sp.Matrix([s[0]*s[1]*t0, t1, s[2]*s[1]*r, s[3]*s[1]*r])
    vector = sp.Matrix(s)
    for k, i in enumerate((1, 0, 0)):
        vector = (w*(q[i]*vector.diff(s[i])-s[i]*vector.diff(q[i]))
                  -(2*k+1)*s[i]*b[i]*vector)
    check((vector-target).expand() == sp.zeros(4, 1))
    print("differentiated vector", len(target))


def contraction():
    # Read the two real actions from trace coordinates on the spin matrices.
    pauli = [msigma(i) for i in (1, 2, 3)]
    sigma = [-sp.I*x for x in pauli] + [sp.eye(2)]
    left, right = [], []
    for x in pauli:
        left.append(sp.Matrix(4, 4, lambda i, j:
                    sp.trace(sigma[i].H*(sp.I*x)*sigma[j])/2))
        right.append(sp.Matrix(4, 4, lambda i, j:
                     -sp.trace(sigma[i].H*sigma[j]*(-sp.I*x))/2))
    for j in range(3):
        k, l = (j+1) % 3, (j+2) % 3
        for matrix, sign in ((left[j], 1), (right[j], -1)):
            check(matrix.T == -matrix and matrix[3, j] == 1 and matrix[k, l] == sign)
            check(matrix.T*matrix == sp.eye(4))
    # Tensor rows are ordered by the measured two-form label, then vector.
    emb = sp.Matrix.vstack(*right)
    check(emb.T*emb == 3*sp.eye(4))
    projection = 3*sp.eye(12)-emb*emb.T
    check(projection*projection == 3*projection and projection.rank() == 8)
    check([(i, x) for i, x in enumerate(projection[8, :]) if x] ==
          [(2, 1), (7, 1), (8, 2)])

    s, h, u = sp.symbols("s:4"), sp.symbols("h:4"), sp.symbols("u:4")
    r, t0, t1 = sp.symbols("R T0 T1")
    d = sp.Matrix([s[0]*s[1]*t0, t1, s[2]*s[1]*r, s[3]*s[1]*r])
    # The two curl signs in eta^T s cancel one another.
    curl = sp.Matrix.hstack(*(x.T*sp.Matrix(s) for x in left))
    dual = sp.Matrix.hstack(*(x.T*sp.Matrix(s) for x in right))
    cross = curl.T*sp.diag(*h)*dual
    vec = sp.Matrix.hstack(*(x*d for x in left))*cross
    term = (
        projection*sp.Matrix.vstack(*(vec[:, i] for i in range(3))))[8]
    even = 0
    for powers, coefficient in sp.Poly(term, *s).terms():
        if not any(k % 2 for k in powers):
            even += coefficient*prod(x**(k//2) for k, x in zip(powers, u))
    check(sp.expand(even-numerator(h, u, r, t0, t1)) == 0)
    print("spin traces, projected rank and parity contraction", projection.rank())


def positive_box():
    a = sp.symbols("a:4")
    b = [sum(a)-x for x in a]
    w = 1+sum(x*y for x, y in zip(a, b))
    q, h, u = [1-x for x in a], [1-x/2 for x in a], [x*(2-x) for x in a]
    p = numerator(h, u, *polynomials(q, u, w, b))

    def coordinates(poly):
        # a_i = 2z_i/(1+z_i). Multiply by (1+z_i)^6 on each axis.
        t = sp.Poly(poly, *a)
        check(max(t.degree_list()) <= 6)
        coeff = dict(t.terms())
        for axis in range(4):
            out = {}
            for powers, c in coeff.items():
                j = powers[axis]
                for m in range(j, 7):
                    label = powers[:axis]+(m,)+powers[axis+1:]
                    out[label] = out.get(label, 0) + c*(2**j)*comb(6-j, m-j)
            coeff = out
        return coeff

    top = coordinates(p)
    bottom = coordinates(2*sum(a)**2*w**3)
    equalities, total = 0, 0
    for powers in product(range(7), repeat=4):
        sym = sum(top.get(t, 0) for t in permutations(powers))
        upper = 24*bottom.get(powers, 0)
        check(abs(sym) <= upper)
        if abs(sym) == upper and upper > 0:
            equalities += 1
        total += 1
    check(equalities > 0 and total == 2401)
    print("box coefficients", total, "sharp positive-denominator equalities", equalities)


def multiply(x, y):
    out = [0]*(len(x)+len(y)-1)
    for i, v in enumerate(x):
        for j, w in enumerate(y):
            out[i+j] += v*w
    return out


@cache
def moment(k, axes):
    # The k-th moment of twice the sum of 1-cos p on these axes.
    if axes == 1:
        return comb(2*k, k)
    return sum(comb(k, j)*moment(j, 1)*moment(k-j, axes-1) for j in range(k+1))


def bounds():
    # T_32(1-2x) by doubling. x = X/16.
    f = [1, -2]
    for _ in range(5):
        f = [2*c for c in multiply(f, f)]
        f[0] -= 1
    check(f[0] == 1 and f[1] == -2*32**2)
    fourth = multiply(f[1:], f[1:])
    fourth = multiply(fourth, fourth)
    check(len(fourth)-1 == 124 and 6+124-1+126 == 255)
    mean = sum(c*Fraction(moment(j+1, 4), 16**j)
               for j, c in enumerate(fourth))/(2*32**2)**4
    check(0 < mean < Fraction(16, 10**9))

    def ratio(k):
        return Fraction(3*(2*k+5), 8*k)
    tail = 8*prod(ratio(k) for k in range(1, 128))/(1-ratio(128))
    err = tail*(2+tail)
    check(0 < err < Fraction(53, 10**11))
    twice = (mean+8*err)/3
    check(0 < twice < Fraction(7, 10**9))
    print("X times filter mean < 16/10^9, relative error < 53/10^11")
    print("grid to integral error < 7/10^9")


if __name__ == "__main__":

    multiplicities()
    derivatives()
    contraction()
    positive_box()
    bounds()
