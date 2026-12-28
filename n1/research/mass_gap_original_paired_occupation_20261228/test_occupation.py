"""Independent finite checks of paired occupation. Run with NumPy and Python 3.11+.

Small rational cases use exterior products. A separate numerical test
assembles the original n=2 AP free kernel in position space and uses
pivoted skew elimination. Neither check supplies any limit estimate.
"""
import itertools
import runpy
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
support = runpy.run_path(str(HERE.parent / "mass_gap_original_link_euler_20261228/test_euler.py"))
word = support["word"]
counts = Counter()


def check(label, result):
    if not result:
        raise AssertionError(label)
    counts[label] += 1


def close(label, observed, expected, tol=2e-11):
    err = np.max(np.abs(observed - expected))
    if not err <= tol * max(1., np.max(np.abs(expected))):
        raise AssertionError((label, err))
    counts[label] += 1


def determinant(a):
    if len(a) == 0:
        return 1
    return sum((-1)**j * x * determinant(np.delete(a[1:], j, axis=1))
               for j, x in enumerate(a[0]) if x)


def frozen(a):
    return tuple(tuple(row) for row in a)


def pencil(c, d, z):
    b = c @ z
    return np.block([[c @ d + b, b], [b, b - c]])


def rational_inputs():
    # A local plus line, a minus line, and the corresponding auxiliary.
    # The two local orientation factors cancel. No division by a vacuum.
    eye = np.eye(4, dtype=object)
    j = np.kron(np.eye(2, dtype=object), np.array([[0, 1], [-1, 0]], dtype=object))
    g = np.diag(np.array([1, 1, -1, -1], dtype=object))
    c = -j @ g
    plus, minus = (eye+g)*Q(1, 2), (eye-g)*Q(1, 2)
    for projection in (0*eye, eye, plus, minus):
        yield eye, j, g, c, plus @ projection + minus @ (eye-projection)
    for a, b in [(Q(3, 5), Q(4, 5)), (Q(5, 13), Q(-12, 13))]:
        for rotation in (eye[:2, :2], j[:2, :2],
                         (3*eye[:2, :2] + 4*j[:2, :2])*Q(1, 5)):
            w = np.vstack((a*eye[:2, :2], b*rotation))
            p = w @ w.T
            yield eye, j, g, c, plus @ p + minus @ (eye-p)


def selections(l):
    for bits in itertools.product((0, 1), repeat=len(l)):
        yield [e for e, bit in zip(l, bits, strict=True) if bit]


def exact_cases():
    for eye, j, g, c, d in rational_inputs():
        a = frozen(pencil(c, d, 0*eye))
        check("split", np.array_equal((eye-d).T @ d + d.T @ (eye-d), 0*eye))
        check("real", np.array_equal(d @ j, j @ d))
        check("form", np.array_equal((c @ d).T, -c @ d))

        def occupy(l):
            rows, coeff = [], 1
            for sig, f in l:
                coeff *= -sig
                for y in (f, f @ j):
                    rows.append(tuple(y)*2)
            return coeff*word(a, tuple(rows))

        basis = [(1, eye[0]), (-1, eye[2])]
        probes = basis + [(1, 2*eye[0]-eye[1]), (-1, eye[2]+3*eye[3])]
        check("total", sum(occupy(l) for l in selections(basis)) == 1)
        if determinant(d) == 0:
            check("zero vacuum", occupy([]) == 0)
            check("saturation", max(occupy(l) for l in selections(basis)) == 1)
        for l in selections(probes):
            val = occupy(l)
            check("sign", val >= 0)
            check("pair permutation", val == occupy(l[::-1]))
            if len(l) > 2:
                check("oversaturation", val == 0)
            z = 0*eye
            for sig, f in l:
                v = f @ j
                gram = np.outer(f, f) + np.outer(v, v)
                check("orientation", np.array_equal(c @ gram,
                      -sig*(np.outer(f, v) - np.outer(v, f))))
                check("partner", np.array_equal(v @ j, -f))
                z += gram
            p = word(frozen(pencil(c, d, z)), ())
            check("expansion", p == sum(occupy(s) for s in selections(l)))
            check("square", p*p == determinant(d + z @ (eye-d)))
            for t in (Q(0), Q(1, 2), Q(99, 100), Q(1)):
                zt = (1-t)*eye + t*z
                pt = word(frozen(pencil(c, d, zt)), ())
                check("strict interior" if t < 1 else "closed end", pt > 0 if t < 1 else pt >= 0)
        for sig, f in probes:
            check("dependent", occupy([(sig, f), (sig, f @ j)]) == 0)
        if not d.any():
            check("negative direction", word(frozen(pencil(c, d, g)), ()) == -1)
            check("wrong sign", occupy([(1, eye[0]), (1, eye[2])]) == -1)


def skew_pivot(matrix):
    # Even free test here is nonsingular, so a tiny pivot is an error.
    a = matrix.copy()
    p = 1 + 0j
    for k in range(0, len(a), 2):
        idx = k + 1 + int(np.argmax(np.abs(a[k, k+1:])))
        if idx != k+1:
            a[:, [k+1, idx]] = a[:, [idx, k+1]]
            a[[k+1, idx]] = a[[idx, k+1]]
            p = -p
        t = a[k, k+1]
        if not abs(t) > 1.e-10:
            raise AssertionError("tiny test pivot")
        p *= t
        cross = np.outer(a[k, k+2:], a[k+1, k+2:])
        a[k+2:, k+2:] -= (cross-cross.T)/t
    return p


def free_ap():
    sites = list(itertools.product(range(2), repeat=4))
    eye = np.eye(16*4*3, dtype=complex)

    def lift(a):
        return np.kron(np.eye(16), np.kron(a, np.eye(3)))

    # At n=2 each forward shift is skew. H^2 is exactly 13 I.
    gamma, j, c = map(lift, [support["G5"], support["SPIN_J"], support["C"]])
    x = 3*eye
    for mu in range(4):
        shift = np.zeros((16, 16))
        for i, site in enumerate(sites):
            other = list(site)
            other[mu] = 1-site[mu]
            shift[i, sites.index(tuple(other))] = (-1)**site[mu]
        close("AP", shift + shift.T, 0)
        x += np.kron(shift, np.kron(support["GAMMA"][mu], np.eye(3)))
    h = gamma @ x
    close("free H", h, h.conj().T)
    close("free square", h@h, 13*eye)
    d = (eye + gamma @ h / np.sqrt(13))/2
    close("free real", d @ j, j @ d.conj())
    close("free split", (eye-d).conj().T@d, -d.conj().T@(eye-d))
    close("free unit", skew_pivot(pencil(c, d, eye)), 1)
    rng = np.random.default_rng(707)
    z = np.zeros_like(eye)
    for sig in (1, -1, 1, -1):
        f = (rng.normal(size=192)+1j*rng.normal(size=192))*(1+sig*gamma.diagonal())/20
        v = f.conj() @ j
        gram = np.outer(f.conj(), f)+np.outer(v.conj(), v)
        close("complex mate", v.conj()@j, -f)
        close("handedness", v@gamma, sig*v)
        close("free orientation", c@gram, -sig*(np.outer(f, v)-np.outer(v, f)))
        z += gram
    vals = []
    for t in (0., 1., 3.):
        a = pencil(c, d, z+t*gram)
        close("free pencil", a+a.T, 0)
        p = skew_pivot(a)
        vals.append(p)
        check("free positive", p.real > 1.e-6 and abs(p.imag) < 1.e-11)
        value = np.linalg.det(d+(z+t*gram)@(eye-d))
        close("free determinant ratio", p*p/value, 1)
    close("free affine", vals[2]-vals[0], 3*(vals[1]-vals[0]))
    check("free slope", vals[1].real > vals[0].real)


def audit():
    replay = runpy.run_path(str(HERE/"verify.py"))
    roster = replay["sources"]()
    check("pins", (len(roster), sum(len(k[1]) for k in roster.values())) == (228, 1466))
    try:
        replay["pin"](HERE/"PairedOccupation.lean", "f"*40)
    except ValueError:
        check("wrong pin", True)
    else:
        raise AssertionError("bad pin accepted")


if __name__ == "__main__":
    audit()
    exact_cases()
    free_ap()
    print(f"PASS {sum(counts.values())} exact and numerical checks in {len(counts)} groups.")
    print(dict(sorted(counts.items())))
