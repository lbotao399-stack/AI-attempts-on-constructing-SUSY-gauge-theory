"""Finite rational tests of (1)-(7) in four-charges.md."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import add, matrix, eye, solve, product, zero


def scale(k, a):
    return [[k*v for v in row] for row in a]


def diff(a, b):
    return add(a, b, -1)


def norm(a):
    return max(sum(map(abs, row)) for row in a)


def sub(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def read(a, rows):
    return sub(a, rows, [0])


def system(m, shifted, seed):
    p = m % 2
    sign = (-1)**(p+1)
    sig = [1, 1, -1, -1]
    # Three selected output channels per component. The input column
    # and the two off-resonant outputs have opposite field parity.
    n = 12
    basis = range(n)
    turns = [(i % 3)-1 for i in basis]
    turns0 = [i for i in basis if turns[i] == 0]
    keep = list(basis) if shifted else [i for i in basis if turns[i]]
    fixed = [i for i in basis if i not in keep]
    d = matrix([[Q(7*i-seed, i+3)] for i in basis])
    f = zero(n, n)
    b = zero(n, n)
    shift = zero(n, n)
    for i in basis:
        j, k = divmod(i, 3)
        tau = sig[j]*m+2*shifted
        shift[i][i] = tau
        f[i][i] = sig[j]*(m+sig[j]+4*turns[i])
        assert 1+tau-f[i][i] == 2*shifted-4*sig[j]*turns[i]
        for a in basis:
            h, t = divmod(a, 3)
            if h == j:
                f[i][a] += sig[j]*Q(3*k-2*t+1, 201+seed)
            if sig[j] == -sig[h]:
                b[i][a] = Q(((i*17+a*13+seed) % 9)-4, 355+seed)
    assert diff(product(f, b), product(b, f)) != zero(n, n)
    exterior_mass = matrix([[Q(1+i*i-seed, 3+i)] for i in basis])
    shell_k = diff(scale(sign, exterior_mass), product(b, d))
    # Ward on A U: its variation sees both K-J and A acting on d.
    variation = add(diff(shell_k, d), product(f, d))
    exterior_a = scale(sign, variation)
    exterior_plain = scale(sign, d)
    exterior_sub = diff(exterior_a, product(shift, exterior_plain))
    rhs = scale(sign, diff(exterior_mass, exterior_sub))
    diag = diff(add(eye(n), shift), f)
    full = add(diag, b)
    assert product(full, d) == rhs
    rhs = read(rhs, keep)
    if fixed:
        correction = product(sub(full, keep, fixed), read(d, fixed))
        assert norm(correction) > 0 and fixed == turns0
        rhs = diff(rhs, correction)
    u = sub(full, keep, keep)
    a = sub(diag, keep, keep)
    c = sub(b, keep, keep)
    exact = read(d, keep)
    assert solve(u, rhs) == exact
    e = solve(a, c)
    ratio = norm(e)
    assert 0 < ratio < Q(1, 10)
    z = zero(len(keep), 1)
    base = solve(a, rhs)
    for j in range(1, 6):
        z = diff(base, product(e, z))
        assert norm(diff(z, exact)) <= ratio**j*norm(exact)
    # Residual bound for perturbed measured vectors using the infinity norm.
    perturb = scale(Q(1, 900), eye(len(keep)))
    w = add(u, perturb)
    noise = scale(Q(1, 445), base)
    obs = add(rhs, noise)
    den = 1/norm(solve(w, eye(len(keep))))-norm(perturb)
    assert den > 0
    assert norm(diff(z, exact))*den <= (norm(diff(product(w, z), obs))
                                       +norm(perturb)*norm(z)+norm(noise))


def compressed_shell():
    # Pj=1. The discarded coordinate is seen after a charge acts.
    proj = matrix([[1, 0]])
    j = matrix([[1], [0]])
    q = matrix([[0, 1], [0, 0]])
    shell = matrix([[2, 0], [-5, 9]])
    residual = product(diff(eye(2), product(j, proj)), product(shell, j))
    assert product(proj, residual) == [[0]]
    assert product(proj, product(q, residual)) == [[-5]]


if __name__ == "__main__":
    compressed_shell()
    for axial in range(-3, 4):
        for shifted in (False, True):
            system(axial, shifted, 11+axial)
    print("Four simultaneous charges, 14 coupled systems, 70 rational iterates passed")
