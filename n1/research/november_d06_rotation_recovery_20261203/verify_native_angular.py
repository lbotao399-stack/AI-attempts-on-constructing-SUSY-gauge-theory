"""Finite-field check of the original angular derivation before integration."""

from pathlib import Path
import runpy

import numpy as np


fixture = runpy.run_path(str(Path(__file__).with_name("verify_physical_stencil.py")))
P, SIDE, SITES = (fixture[key] for key in ("PRIME", "SIDE", "SITES"))
block = fixture["block"]
I3, I4 = fixture["EYE3"], fixture["EYE4"]
HALF = pow(2, -1, P)


def move(site, axis, step):
    result = list(site)
    result[axis] = (result[axis] + step) % SIDE
    return tuple(result)


def velocity(site, axis):
    return (1 - site[1], site[0] - 1, 0, 0)[axis]


def quaternion(site, axis):
    color_axis = (axis + site[axis] + site[(axis + 3) % 4]) % 3
    q = np.array([3, 0, 0, 0], dtype=np.int64)
    q[1 + color_axis] = 4 * (-1) ** (site[(axis + 1) % 4] + axis)
    return q * pow(5, -1, P) % P


def multiply(q, r):
    scalar = q[0] * r[0] - q[1:] @ r[1:]
    vec = q[0] * r[1:] + r[0] * q[1:] + np.cross(q[1:], r[1:])
    return np.r_[scalar, vec] % P


def conjugate(q):
    return np.r_[q[0], -q[1:]] % P


def skew(v):
    x, y, z = v
    return np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]], dtype=np.int64)


def adjoint(q):
    s, v = q[0], q[1:]
    return ((s*s - v @ v)*I3 + 2*np.outer(v, v) + 2*s*skew(v)) % P


def adjoint_derivative(q, dq):
    s, v, ds, dv = q[0], q[1:], dq[0], dq[1:]
    return (2*(s*ds - v @ dv)*I3 + 2*np.outer(dv, v) + 2*np.outer(v, dv)
            + 2*ds*skew(v) + 2*s*skew(dv)) % P


def forward_edges(site, steps):
    current = site
    for axis, step in steps:
        target = move(current, axis, step)
        yield (current if step == 1 else target, axis), step
        current = target
    assert current == site


def tangent_links():
    derivatives = {}
    for site in SITES:
        for mu in range(4):
            edge = (site, mu)
            v = np.zeros(3, dtype=np.int64)
            for nu in range(4):
                if nu == mu:
                    continue
                loop = list(forward_edges(site, [(nu, 1), (mu, -1), (nu, -1), (mu, 1)]))
                assert all(used != edge for used, _ in loop)
                word = np.array([1, 0, 0, 0], dtype=np.int64)
                for used, sign in loop:
                    q = quaternion(*used)
                    word = multiply(word, q if sign > 0 else conjugate(q))
                v -= velocity(site, nu) * word[1:]
            v %= P  # (word^{-1}-word)/2 is the purely imaginary -Im(word)
            q = quaternion(*edge)
            rot = adjoint(q)
            assert np.array_equal(rot, fixture["color_link"](*edge))
            dq = multiply(np.r_[0, v], q)
            assert q @ dq % P == 0
            d_rot = adjoint_derivative(q, dq)
            assert np.array_equal(d_rot, 2*skew(v) @ rot % P)
            assert not np.any((d_rot.T @ rot + rot.T @ d_rot) % P)
            derivatives[edge] = d_rot
    assert any(np.any(entry) for entry in derivatives.values())
    return derivatives


def product(left, right):
    # Wilson and angular matrices have bounded row support. Keep every entry.
    result = np.empty((len(left), right.shape[1]), dtype=np.int64)
    for i, row in enumerate(left):
        columns = np.flatnonzero(row)
        result[i] = row[columns] @ right[columns] % P
    return result


def check():
    d, charge = fixture["wilson"]()
    gammas, c_spin = fixture["clifford"]()
    c12 = np.kron(c_spin, I3)
    deriv = tangent_links()
    f = {x: (1 + 3*x[0] + x[1]**2 + 5*x[0]*x[3]) * (x[2] != 2) for x in SITES}
    orbital, yd, jb, jg = [np.zeros_like(d) for _ in range(4)]
    local_test, angular_test = np.zeros_like(d), np.zeros_like(d)
    sigma = gammas[1] @ gammas[0] % P * HALF % P
    for site in SITES:
        at = block(site)
        orbital[at, at] -= np.kron(sigma, I3)
        local_test[at, at] = f[site] * c12
        lf = 0
        for mu in range(4):
            target = move(site, mu, 1)
            bt = block(target)
            seam = -1 if mu == 0 and target[0] == 0 else 1
            rot = fixture["color_link"](site, mu)
            transport = seam * rot
            d_rot = seam * deriv[site, mu]
            yd[at, bt] -= np.kron((I4-gammas[mu])*HALF % P, d_rot)
            yd[bt, at] -= np.kron((I4+gammas[mu])*HALF % P, d_rot.T)
            speed = velocity(site, mu)
            assert speed == velocity(target, mu)
            path = np.kron(I4, transport)
            orbital[at, bt] += (speed*HALF % P) * path
            orbital[bt, at] -= (speed*HALF % P) * path.T
            jump = speed*(f[target]-f[site])
            bond = np.kron(c_spin, transport) * HALF % P
            reverse = -bond.T
            # N2 on this individual bond: expand (chi_x-T chi_y)^T C (chi_x-T chi_y)/4.
            difference_row = np.column_stack((np.eye(12, dtype=np.int64), -path))
            g_from_difference = (difference_row.T @ c12 % P @ difference_row) % P * HALF % P
            g_from_bond = np.block([[c12 * HALF % P, -bond],
                                    [-reverse, c12 * HALF % P]]) % P
            assert np.array_equal(g_from_difference, g_from_bond)
            jb[at, bt] += jump*bond
            jb[bt, at] += jump*reverse
            jg[at, at] += (jump*HALF % P)*c12
            jg[bt, bt] += (jump*HALF % P)*c12
            jg[at, bt] -= jump*bond
            jg[bt, at] -= jump*reverse
            lf -= speed*HALF*(f[target]-f[move(site, mu, -1)])
        angular_test[at, at] = lf % P * c12
    orbital %= P
    yd %= P
    kinetic = product(charge, d)
    assert orbital.trace() % P == 0
    assert not np.any((product(orbital.T, charge) + product(charge, orbital)) % P)
    direct_score = product(orbital.T, kinetic) + product(kinetic, orbital) + product(charge, yd)
    commutator_score = product(charge, (yd + product(d, orbital) - product(orbital, d)) % P)
    assert np.any(commutator_score)
    assert not np.any((commutator_score + commutator_score.T) % P)
    assert not np.any((direct_score - commutator_score) % P)
    varied = product(orbital.T, local_test) + product(local_test, orbital)
    assert np.any(jb % P) and np.any(jg % P) and np.any(angular_test % P)
    assert not np.any((varied + jb) % P)
    assert not np.any((angular_test - varied + jg) % P)
    print(f"{SIDE}^4 AP/P nonflat Wilson fixture over F_{P}: {len(deriv)} exact link tangents, "
          f"{len(deriv)*3} own-edge exclusions, trace(A)=0; N1-N3 quadratic matrices pass "
          f"({d.size} entries each).")


if __name__ == "__main__":
    check()
