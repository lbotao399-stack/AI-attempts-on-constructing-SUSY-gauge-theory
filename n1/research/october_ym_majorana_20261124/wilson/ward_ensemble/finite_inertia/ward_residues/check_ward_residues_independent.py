"""Independent fundamental clovers, direct spin traces, and rational interpolation."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import numpy as np
from check_resultants import fixed_links
from modular_ward import WilsonField


P = 7681
ORIGINS = (0, 21, 111, 126)
PLANES = tuple(combinations(range(4), 2))


def links(mu, w):
    specs = [
        (0, (mu + 1) % 4, (1, 2, 1)),
        (36, 3, (2, -1, 3)),
        (216, 1, (2, 1, -1)),
        (432, 2, (-1, 2, 2)),
        (648, 3, (3, -2, 1)),
        (222, 0, (1, 1, -3)),
        (468, 0, (-2, 2, 1)),
        (649, 2, (1, 3, -2)),
    ]
    result = {}
    for site, direction, t in specs:
        norm = sum(j * j for j in t)
        result[site, direction] = (
            np.array((1 - norm, *(2 * j for j in t))) * pow(1 + norm, -1, P) % P
        )
    shared = fixed_links(w, mu)
    assert set(result) == set(shared) and all(
        np.array_equal(v, shared[k]) for k, v in result.items()
    )
    affected = set(result) | {(0, mu)}
    counts = []
    for origin in ORIGINS:
        count = 0
        for i, j in PLANES:
            word = [(i, 1), (j, 1), (i, -1), (j, -1)]
            for turn in range(4):
                x = origin
                for axis, sign in word[turn:] + word[:turn]:
                    if sign < 0:
                        x = w.backward[x, axis]
                    count += (x, axis) in affected
                    if sign > 0:
                        x = w.forward[x, axis]
                assert x == origin
        counts.append(count)
    assert counts == [14, 0, 0, 0]
    return result


def fundamental(q, i):
    w, x, y, z = np.moveaxis(q, -1, 0)
    return (
        np.stack((w - i * z, -i * x - y, -i * x + y, w + i * z), axis=-1).reshape(
            q.shape[:-1] + (2, 2)
        )
        % P
    )


def invert(u):
    return np.stack(
        (u[..., 1, 1], -u[..., 0, 1], -u[..., 1, 0], u[..., 0, 0]), axis=-1
    ).reshape(u.shape)


def vectors(u, i):
    return (
        np.stack(
            (
                -(u[..., 0, 1] + u[..., 1, 0]) * pow(2 * i, -1, P),
                (u[..., 1, 0] - u[..., 0, 1]) * pow(2, -1, P),
                (u[..., 1, 1] - u[..., 0, 0]) * pow(2 * i, -1, P),
            ),
            axis=-1,
        )
        % P
    )


def clovers(w, defects):
    q = w.links(defects)
    u = fundamental(q, w.I)
    inverse = invert(u)
    sites = np.arange(w.v)
    identity = np.eye(2, dtype=np.int64)
    sums = []
    for mu, nu in PLANES:
        word = [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]
        total = np.zeros((w.v, 2, 2), dtype=np.int64)
        for turn in range(4):
            x = sites
            leaf = identity
            for axis, sign in word[turn:] + word[:turn]:
                if sign < 0:
                    x = w.backward[x, axis]
                    leaf = leaf @ inverse[x, axis] % P
                else:
                    leaf = leaf @ u[x, axis] % P
                    x = w.forward[x, axis]
            assert np.array_equal(x, sites)
            total += leaf
        sums.append(vectors(total, w.I) * pow(2, -1, P) % P)
    result = np.stack(sums, axis=1)
    assert np.array_equal(result, w.clovers(q))
    assert not np.any(result[list(ORIGINS[1:])])
    imaginary = fundamental(np.eye(4, dtype=np.int64)[1:], w.I)
    for key, quat in defects.items():
        rotations = vectors(u[key] @ imaginary % P @ inverse[key] % P, w.I).T
        assert np.array_equal(rotations, w.rot(quat))
    return result


def direct_measure(w, defects, check_global):
    f = clovers(w, defects)
    sinks = np.arange(w.v) if check_global else np.flatnonzero(np.any(f, axis=(1, 2)))
    det, cols = w.columns(defects, ORIGINS, sinks)
    if not det:
        return None
    if check_global:
        w.check_columns(defects, ORIGINS, cols)
    basis = np.array([w.gamma[mu] @ w.gamma[nu] % P for mu, nu in PLANES])
    lookup = {int(site): k for k, site in enumerate(sinks)}
    numbers = np.zeros((3, 3, 2), dtype=np.int64)
    for origin_index, origin in enumerate(ORIGINS):
        electric = f[origin, :3].T @ basis[:3].reshape(3, 16) % P
        magnetic = f[origin, 3:].T @ basis[3:].reshape(3, 16) % P
        if not electric.any() and not magnetic.any():
            continue
        all_sources = np.array([electric, magnetic, (electric + magnetic) % P]).reshape(
            3, 3, 4, 4
        )
        for site in np.flatnonzero(np.any(f, axis=(1, 2))):
            date = w.coords[site, 0]
            if date not in (1, 2, 3):
                continue
            k = lookup[site]
            green = (
                cols[k * 12 : k * 12 + 12, 12 * origin_index : 12 * origin_index + 12]
                .reshape(4, 3, 4, 3)
                .transpose(1, 3, 0, 2)
            )
            chi = (f[site].T @ basis.reshape(6, 16) % P).reshape(3, 4, 4)
            tau = (f[site, :3].T @ w.gamma[1:].reshape(3, 16) % P).reshape(3, 4, 4)
            matrices = (
                [(0, chi)] if date == 2 else [(1, tau), (2, chi @ w.gamma[0] % P)]
            )
            weight = 1 if date == 2 else (1 if date == 3 else -1) * pow(2, -1, P)
            for channel, mat in matrices:
                # Four-dimensional spin matrices for each of the nine color pairs.
                spins = mat[:, None] @ green % P
                for s, src in enumerate(all_sources):
                    full = (spins @ src[None, :] % P).sum(axis=(0, 1)) % P
                    numbers[s, channel] -= weight * np.array(
                        [np.trace(full), np.trace(w.gamma[0] @ full)]
                    )
    result = numbers * pow(4, -1, P) % P
    if check_global:
        det2, production = w.measure(defects, ORIGINS)
        assert det == det2 and np.array_equal(result, production)
    return result.ravel().tolist()


def solve(a, b):
    matrix = np.column_stack((a, b)) % P
    n = len(a)
    for j in range(n):
        row = next(k for k in range(j, n) if matrix[k, j])
        matrix[[j, row]] = matrix[[row, j]]
        matrix[j] = matrix[j] * pow(int(matrix[j, j]), -1, P) % P
        coeff = matrix[:, j].copy()
        coeff[j] = 0
        matrix = (matrix - coeff[:, None] * matrix[j]) % P
    return matrix[:, n:]


def trim(poly):
    poly = list(poly)
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def gcd(a, b):
    a, b = trim(a), trim(b)
    while b:
        while len(a) >= len(b):
            c = int(a[-1]) * pow(int(b[-1]), -1, P) % P
            offset = len(a) - len(b)
            for j, bj in enumerate(b):
                a[offset + j] = (int(a[offset + j]) - c * int(bj)) % P
            a = trim(a)
        a, b = b, a
    return len(a) - 1


def check(m, mu):
    w = WilsonField(P, 6, m.numerator * pow(m.denominator, -1, P) % P)
    static = links(mu, w)
    nodes = []
    data = []
    for y in range(2, 80):
        inv = pow(y, -1, P)
        q = np.array(
            [(y + inv) * pow(2, -1, P) % P, 0, 0, (y - inv) * pow(2 * w.I, -1, P) % P]
        )
        row = direct_measure(w, static | {(0, mu): q}, not nodes)
        if row is None:
            continue
        nodes.append(y)
        data.append(row)
        if len(nodes) == 24:
            break
    assert len(nodes) == 24
    powers = np.array([[pow(y, j, P) for j in range(13)] for y in nodes])
    f = np.array(data) * powers[:, 2:3] % P
    # Recover the full denominator from the first physical scalar, independently of determinants.
    fit = solve(
        np.column_stack((powers[:21], -f[:21, 0:1] * powers[:21, :8] % P)),
        f[:21, 0:1] * powers[:21, 8:9] % P,
    ).ravel()
    den = np.r_[fit[13:], 1]
    values = powers[:, :9] @ den % P
    assert den[0] and np.all(values) and not den[1::2].any()
    num = solve(powers[:13], f[:13] * values[:13, None] % P)
    assert np.array_equal(powers @ num % P, f * values[:, None] % P)
    degrees = [gcd(den, col) for col in num.T]
    assert degrees == [0] * 18
    return dict(
        mass=str(m),
        direction=mu,
        den=[int(c) for c in den],
        nodes=nodes,
        gcd_degrees=degrees,
    )


if __name__ == "__main__":
    reference = [
        json.loads(line)
        for line in Path(__file__)
        .with_name("ward_residues_prime7681.jsonl")
        .read_text()
        .splitlines()
    ]
    assert len(reference) == 8
    for index, (m, mu) in enumerate(
        (m, mu) for m in (Fraction(-3, 4), Fraction(-7, 8)) for mu in range(4)
    ):
        actual = check(m, mu)
        assert actual == reference[index]
        print(m, mu, "18 verified coprime projections", flush=True)
