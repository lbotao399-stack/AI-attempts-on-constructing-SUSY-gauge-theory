"""Small exact checks for the occupied wave, reset and triangular tuning equations.

These test finite identities. They do not bound the interacting integral.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
import sympy as sp

counts = Counter()


def equal(label, left, right):
    if left != right:
        raise ArithmeticError((label, left, right))
    counts[label] += 1


def reject(label, left, wrong):
    if left == wrong:
        raise ArithmeticError(("missed control", label, left))
    counts["reject " + label] += 1


def wave():
    eye, imag = sp.eye(4), sp.I
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -imag], [imag, 0]]), sp.diag(1, -1)]
    upper = [sp.eye(2)] + [-imag*s for s in pauli]
    gamma = [sp.Matrix.vstack(sp.zeros(2).row_join(a),
                              a.H.row_join(sp.zeros(2))) for a in upper]
    chir = sp.diag(1, 1, -1, -1)
    plus, minus = (eye + chir)/2, (eye - chir)/2
    t = [imag*plus*v*minus/2 for v in gamma]
    for i, j in product(range(4), repeat=2):
        equal("spin-color trace", 2*3*sp.trace(t[i].H*t[j])/3, int(i == j))
    for mu, j in product(range(4), (1, 2, 3)):
        # The ideal single-axis Wilson symbol has omega=1.
        # Rational points on the circle, paired with the opposite momentum.
        c = sp.Rational(16-j*j, 16+j*j)
        s = sp.Rational(8*j, 16+j*j)
        graphs = []
        for sign in (-1, 1):
            sn = sign*s
            H = (eye + chir*(-c*eye+imag*sn*gamma[mu]))/2
            equal("Wilson projector", H*H, H)
            # Project a varied frame, solve for its graph, and extract
            # the scalar by the compression determinant on the full space.
            v = sp.Symbol("v")
            frame = eye + v*(minus-plus)/2
            norm = H*frame*H+eye-H
            graph = (eye-H)*frame*H*norm.inv()
            diff = graph.diff(v).subs(v, 0)
            linear = -(eye-H)*plus*H
            equal("wave graph", diff, linear)
            reject("wave sign", diff, -linear)
            scalar = sp.diff((1+v)*norm.det(), v).subs(v, 0)
            equal("compression scalar", scalar, 1-sp.trace(H*(plus-eye/2)*H))
            graphs.append(linear)
        signed = 2*sp.trace(t[mu].H*(graphs[1]-graphs[0]))/(2*s)
        equal("paired Wilson reading divided by sine", signed, -(1+c)/2)
        reject("missing time sign", signed,
               2*sp.trace(t[mu].H*(graphs[1]+graphs[0]))/(2*s))

    # Signed-axis transformations, both directions of the short stencil.
    for alpha in range(4):
        spin = chir*gamma[alpha]
        for mu, sign in product(range(4), (-1, 1)):
            opposite = sign*plus*gamma[mu]*minus/4
            new_sign = sign*(-1 if alpha == mu else 1)
            transformed = -spin*opposite.H*spin.H
            expected = -new_sign*plus*gamma[mu]*minus/4
            equal("particle-hole reflected edge", transformed, expected)
            reject("incorrect reversal sign", -transformed, expected)


def lattice():
    # Gram test for the proper signed-axis group, plus all reflections
    # on two-forms. Work in the six oriented positive planes.
    planes = list(combinations(range(4), 2))
    for a, b in product(range(4), repeat=2):
        signs = [s[a]*s[b] for s in product((-1, 1), repeat=4)
                 if s[0]*s[1]*s[2]*s[3] == 1]
        equal("proper average", sum(signs), 8*int(a == b))
    for x, y in product(planes, repeat=2):
        val = sum(s[x[0]]*s[x[1]]*s[y[0]]*s[y[1]]
                  for s in product((-1, 1), repeat=4))
        equal("curl reflection average", val, 16*int(x == y))
    for xy in planes:
        equal("plane orbit", {tuple(sorted((p[xy[0]], p[xy[1]])))
                              for p in permutations(range(4))}, set(planes))

    # Direct finite differences on affine potentials, with origin shifts.
    def edge(u, i, direction, m, n):
        # A_n(u)=u_m. Read the negative edge at its actual positive base.
        tail = u[m]-int(i == m and direction == -1)
        return direction*int(i == n)*(tail+7) + direction*(i+1)

    for (m, n), (i, j), si, sj in product(planes, planes, (-1, 1), (-1, 1)):
        u = [4, -3, 7, -8]
        result = 0
        for k, step in ((i, si), (j, sj), (i, -si), (j, -sj)):
            result += edge(u, k, step, m, n)
            u[k] += step
        equal("oriented clover curl", si*sj*result, int((m, n) == (i, j)))

    # The phases are given in units of pi. At ties keep both signs.
    for n0, m, L, level in product((4, 8, 32), (1, 3, 9), (3, 9), range(4)):
        n = n0*m*L**level
        equal("thermal mode", (n//n0) % 2, 1)
        equal("periodic mode", (2*n//n0) % 2, 0)
        for sign in (-1, 1):
            for d in (0, 1, n//2, n-1):
                shortest = [d] if d < n//2 else [d-n] if d > n//2 else [d, d-n]
                # Every term after stripping the path sign must give the
                # same phase on the physical antiperiodic momentum.
                for lift in shortest:
                    winding = (d-lift)//n
                    phase = (F(sign*lift, n0)+winding) % 2
                    equal("thermal displacement", phase, F(sign*d, n0) % 2)
                    if winding:
                        reject("missing seam", F(sign*lift, n0) % 2, phase)


def masks():
    for good_x, good_y, select in product((0, 1), repeat=3):
        if good_y > good_x or good_y > select:
            continue
        # Direct, selected row, higher classical correction, plus old
        # exponent. D and R are the clipped and the masked unit prices.
        for n in (1, 2, 7):
            raw = F(n+1, 13)
            D = raw if good_y else F(n+5, 5)
            D += select*F(3, 7)+good_x*F(1, 11)
            R = good_y*(raw+F(3, 7)+F(1, 11))
            beta, loc, dq = F(7, 3)+n, F(n, 8), -F(1, 12)
            c, old = F(3, n+4), F(2*n, 17)
            value = -beta*D+good_x*(old+c)
            regular = good_x*old+(-loc+dq)*R
            failed = -(1-good_x)*c+(-loc+dq)*(D-R)
            recovered = -(beta-loc+dq)*D + c+regular+failed
            equal("clipped exponent reset", recovered, value)
            if not good_y:
                reject("omitted failed test", recovered-failed, value)
            reject("reversed reset", recovered+2*(-loc+dq)*D, value)
            stencil = F(11, n+3)
            pair = (good_x-good_y)*stencil
            equal("short and long compensation", recovered+pair-pair, value)
            if good_x != good_y:
                reject("omitted wave compensation", recovered+pair, value)


def marginal():
    # Gauge marginal for mixed held and unheld coordinates. Integrate
    # out the last component by completing its square, with complex beta.
    C = sp.Matrix([[5, 1, 2], [1, 4, -1], [2, -1, 7]])
    for a, b, y in product((3, 7), (1, 4), (4, 9)):
        beta = a + sp.I*b
        precision = beta*C.inv()/y
        kept = C[:2, :2]
        reduced = (precision[:2, :2] -
                   precision[:2, 2:]*precision[2:, :2]/precision[2, 2])
        equal("complex Schur marginal", reduced.applyfunc(sp.expand), beta*kept.inv()/y)
        equal("marginal normalization squared",
              sp.simplify(precision.det()/precision[2, 2]-reduced.det()), 0)
        x, z = sp.symbols("x z", real=True)
        coords = sp.Matrix([x, z])
        exponent = (coords.T*reduced*coords)[0]
        real = a*(coords.T*kept.inv()*coords)[0]/y
        equal("real exponent", sp.expand(sp.re(exponent)-real), 0)
        ratio = sp.simplify(abs(reduced.det()) / (a*kept.inv()/y).det())
        equal("joint modulus squared", ratio, sp.Rational(a*a+b*b, a*a))
        reject("normalize independently at a shared endpoint", ratio, ratio**2)


def recursion():
    # The correction at j sees the entire set of future trial couplings.
    # Direct backward elimination and the simultaneous linear system must agree.
    for n in range(1, 9):
        inc = [sp.Rational(-7*j-11, 15) for j in range(n)]
        delta = [sp.Rational(j+1, 71) for j in range(n)]
        A = sp.Matrix(n, n+1, lambda i, j: sp.Rational(i+j+1, 4000*n**3)
                      if j > i else 0)
        b = sp.symbols("b0:"+str(n+1))
        target = sp.Symbol("target")
        d = A*sp.Matrix(b)+sp.Matrix(delta)
        errors = [b[0]-target]
        for j in range(n):
            errors.append(b[j+1]-target+sum(inc[:j+1])-sum(d[:j+1, 0]))
        system, rhs = sp.linear_eq_to_matrix(errors, b)
        solution = system.inv()*rhs
        backward = [None]*n+[sp.Symbol("bare")]
        for j in reversed(range(n)):
            backward[j] = sp.expand(backward[j+1]+inc[j]-delta[j]-
                                    sum(A[j, k]*backward[k] for k in range(j+1, n+1)))
        bare = sp.solve(backward[0]-target, backward[n])[0]
        for j in range(n+1):
            actual = sp.expand(backward[j].subs(backward[n], bare))
            equal("triangular inversion", actual, sp.expand(solution[j]))
            dy = actual.diff(target)
            equal("inverse bound", abs(dy-1) <= sp.Rational(1, 399), sp.true)
        reject("absent interaction shift", sp.expand(solution[n]), target-sum(inc))

    # Powers of pi are suppressed in these two angular coefficients.
    gauge = -F(4*8, 8)*(F(1, 4)-4*F(1, 24)-1)
    screen = F(8, 12)
    equal("coefficient six", 2*(gauge-screen), 6)
    reject("doubled spinor", 2*(gauge-2*screen), 6)


if __name__ == "__main__":
    wave()
    lattice()
    masks()
    marginal()
    recursion()
    print(dict(counts))
    controls = sum(v for k, v in counts.items() if k.startswith("reject "))
    print("PASS", sum(counts.values()), "exact checks including", controls, "negative controls")
