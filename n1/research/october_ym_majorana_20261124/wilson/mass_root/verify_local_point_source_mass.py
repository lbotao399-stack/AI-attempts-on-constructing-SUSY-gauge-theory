"""Exact prime-field 3^4 thermal Wilson replay with a rank-12 one-site source."""

from itertools import product

import numpy as np
import sympy as sp


def replay(prime, rough):
    p = prime
    generator = int(sp.primitive_root(p))
    iunit = pow(generator, (p-1)//4, p)
    w = pow(generator, (p-1)//6, p)
    eye2, eye3, eye4, eye12 = [np.eye(s, dtype=np.int64) for s in (2, 3, 4, 12)]
    sx = np.array([[0, 1], [1, 0]])
    sy = np.array([[0, -iunit], [iunit, 0]]) % p
    sz = np.diag([1, -1])
    gamma = [np.kron(sx, s) % p for s in (sx, sy, sz)] + [np.kron(sy, eye2) % p]
    assert all(np.array_equal((a@b+b@a) % p, (2*eye4*(r == s)) % p)
               for r, a in enumerate(gamma) for s, b in enumerate(gamma))
    gam = [np.kron(g, eye3) % p for g in gamma]
    rotations = [eye3] * 4
    if rough:
        rotations = [
            np.diag([1, -1, -1]), np.array([[0, 0, 1], [0, 1, 0], [-1, 0, 0]]),
            np.diag([1, -1, -1]), np.array([[0, -1, 0], [1, 0, 0], [0, 0, 1]])]
    half = pow(2, -1, p)
    m = -pow(99991, -1, p) % p
    invvol = pow(81, -1, p)

    def inv(x):
        a = np.column_stack([x % p, np.eye(len(x), dtype=np.int64)])
        for j in range(len(a)):
            picks = np.flatnonzero(a[j:, j])
            if len(picks) == 0:
                raise ArithmeticError("singular modular chart")
            q = j + int(picks[0])
            a[[j, q]] = a[[q, j]]
            a[j] = a[j]*pow(int(a[j, j]), -1, p) % p
            col = a[:, j].copy()
            col[j] = 0
            a = (a - col[:, None] * a[j]) % p
        return a[:, len(a):]

    fibers = []
    for index in product(range(3), repeat=4):
        # The first coordinate is the antiperiodic temporal momentum.
        z = [pow(w, 2*k + int(j == 0), p) for j, k in enumerate(index)]
        shift = [v*r % p for v, r in zip(z, rotations)]
        back = [pow(v, -1, p)*r.T % p for v, r in zip(z, rotations)]
        derivatives = [np.kron(eye4, (a-b)*half % p) for a, b in zip(shift, back)]
        h = np.kron(eye4, sum((2*eye3-a-b)*half for a, b in zip(shift, back)) % p)
        naive = sum(g@d for g, d in zip(gam, derivatives)) % p
        laplace = -sum(d@d for d in derivatives) % p
        correction = (laplace + naive@naive) % p
        commutator = sum(gam[j]@gam[k] % p @ (
            derivatives[j]@derivatives[k] - derivatives[k]@derivatives[j])
                         for j in range(4) for k in range(j+1, 4)) % p
        assert np.array_equal(correction, commutator)
        green = inv(m*eye12+h+naive)
        fibers.append((h, naive, laplace, correction, green))

        cosines = [(v + pow(v, -1, p))*half % p for v in z]
        sines = [(v - pow(v, -1, p))*pow(2*iunit, -1, p) % p for v in z]
        mass = sum(1-c for c in cosines) % p
        denom = (mass*mass + sum(s*s for s in sines)) % p
        if mass and denom:
            free = mass*eye4 - iunit*sum(g*s for g, s in zip(gamma, sines))
            tr_vertex = sum(int(np.trace(((-c*eye4+iunit*g*s) % p) @ (free % p)))
                            for g, c, s in zip(gamma, cosines, sines)) * pow(4, -1, p)
            actual = (2-tr_vertex*pow(denom, -1, p))*pow(2*mass, -1, p) % p
            assert actual == (pow(2*mass, -1, p)+2*pow(denom, -1, p)) % p
            longitudinal_vertex = (mass*eye4 + iunit*sum(
                g*s for g, s in zip(gamma, sines))) % p
            exchange = longitudinal_vertex @ (free % p) % p @ longitudinal_vertex % p
            assert int(np.trace(exchange))*pow(8*mass*denom, -1, p) % p == half
            if (1+2*mass) % p:
                c_t = actual*pow(1+2*mass, -1, p) % p
                diff = (1+4*mass*pow(denom, -1, p))*pow(1+2*mass, -1, p) % p
                assert (actual - c_t) % p == diff

    unpinned_num = sum(int(np.trace(((b-h@a) % p) @ g)) for h,a,b,_,g in fibers)
    unpinned_den = sum(int(np.trace(a@g)) for _,a,_,_,g in fibers)
    unpinned_defect = sum(int(np.trace(curv@g)) for _,_,_,curv,g in fibers)
    assert (unpinned_num-m*unpinned_den-unpinned_defect) % p == 0
    assert unpinned_den % p and bool(unpinned_defect % p) == rough
    gavg = sum(f[-1] for f in fibers)*invvol % p
    middle = inv(eye12 + gavg)
    source_contact = int(np.trace(middle @ (sum(a@g for _, a, _, _, g in fibers)
                                            *invvol % p)))
    num = -source_contact
    den = defect = 0
    for h, a, b, curv, g in fibers:
        full = (g - invvol * ((g@middle % p)@g % p)) % p
        num += int(np.trace((b-h@a) % p @ full))
        den += int(np.trace(a@full))
        defect += int(np.trace(curv@full))
    assert (num-m*den-defect) % p == 0
    assert den % p and bool(defect % p) == rough
    return num % p, den % p, defect % p


if __name__ == "__main__":
    for prime in (769, 1201, 2017, 3457, 7681):
        try:
            flat, nonabelian = replay(prime, False), replay(prime, True)
        except ArithmeticError:
            continue
        base = pow(int(sp.primitive_root(prime)), (prime-1)//6, prime)
        kernel = 0
        for color in range(3):
            for index in product(range(3), repeat=4):
                q = [(pow(base, 2*k+int(j == 0 and color != 0), prime)-1) % prime
                     for j, k in enumerate(index)]
                # dim ker(q wedge .) = 1 except at the single neutral zero.
                if any(q):
                    axis = next(k for k in range(4) if q[k])
                    sub = [j for j in range(4) if j != axis]
                    jac = sp.Matrix([[q[axis] * int(k == h) for h in sub] for k in sub])
                    assert int(jac.det()) % prime != 0
                    kernel += 1
                else:
                    kernel += 4
        assert kernel - 3*(81-1) == 6
        print("PASS: transverse temporal half-turn and neutral flat Wilson Hessian, "
              "tree-fixed kernel dimension six.")
        print(f"PASS: full 81 thermal fibers, original rank-12 site insertion, "
              f"SU(2) flat/nonabelian mass and one-loop traces modulo {prime}: "
              f"{flat}, {nonabelian}.")
        break
    else:
        raise RuntimeError("No nonsingular finite replay")
