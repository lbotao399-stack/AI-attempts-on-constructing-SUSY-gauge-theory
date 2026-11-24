"""One-loop Wilson forest contraction by exact finite-field coarse Bloch fibers."""

from itertools import product
import numpy as np


def inverse(matrix, prime):
    """Gauss-Jordan elimination with modular pivoting over a prime field."""
    dim = len(matrix)
    augmented = np.concatenate((matrix % prime, np.eye(dim, dtype=np.int64)), axis=1)
    for j in range(dim):
        choices = np.flatnonzero(augmented[j:, j])
        if not len(choices):
            raise ValueError(("singular", j))
        k = j + int(choices[0])
        if k != j:
            augmented[[j, k]] = augmented[[k, j]]
        row = augmented[j] * pow(int(augmented[j, j]), -1, prime) % prime
        factors = augmented[:, j].copy()
        augmented = (augmented - factors[:, None] * row) % prime
        augmented[j] = row
    return augmented[:, dim:]


def mm(a, b, p):
    # Every reduced product and its int64 accumulation stay below 2^63.
    if max(a.shape[-1], 1) * (p - 1) ** 2 >= 2**63:
        raise ValueError("integer accumulation exceeds signed 64-bit range")
    return ((a % p) @ (b % p)) % p


def run(cs, prime, mass=0, progress=False, check_pairs=False):
    if not 5 <= prime <= 1009 or any(
        prime % i == 0 for i in range(2, int(prime**0.5) + 1)
    ):
        raise ValueError("Use a prime in [5, 1009] for bounded integer arithmetic")
    if (
        len(cs) != 4
        or min(cs) < 1
        or any((prime - 1) % order for order in (4, 2 * cs[0], *cs))
    ):
        raise ValueError("The prime field must split all declared Bloch phases")
    cells = list(product(*map(range, cs)))
    sites = list(product(range(3), repeat=4))
    idx = {r: i for i, r in enumerate(sites)}

    def advance(r, d):
        y = list(r)
        y[d] = (y[d] + 1) % 3
        return tuple(y)

    def forest(r, d):
        return r[d] < 2 and not any(r[d + 1 :])

    links = [(r, d) for r in sites for d in range(4) if not forest(r, d)]
    maplink = {e: i for i, e in enumerate(links)}
    n = len(links)
    g_one = np.eye(2, dtype=np.int64)
    imag = next(i for i in range(prime) if i * i % prime == prime - 1)
    sx = np.array([[0, 1], [1, 0]], dtype=np.int64)
    sy = np.array([[0, -imag], [imag, 0]], dtype=np.int64)
    sz = np.diag([1, -1])
    gam = [np.kron(sx, g_one), np.kron(sy, sx), np.kron(sy, sy), np.kron(sy, sz)]
    eye = np.eye(4, dtype=np.int64)
    proj = [
        ((eye - g) * pow(2, -1, prime) % prime, (eye + g) * pow(2, -1, prime) % prime)
        for g in gam
    ]
    q = np.tile(eye, (1, 81)) * pow(9, -1, prime) % prime

    def root(order):
        return next(
            z
            for z in range(1, prime)
            if pow(z, order, prime) == 1
            and all(pow(z, k, prime) != 1 for k in range(1, order) if order % k == 0)
        )

    coarse = [root(s) for s in cs]
    phase = (root(2 * cs[0]), 1, 1, 1)

    def dual(phase):
        return tuple(pow(z, -1, prime) for z in phase)

    def gradient(phase):
        """Return the stacked fine curl and normalized 81-path coarse gradient."""
        curl = np.zeros((6 * 81, n), dtype=np.int64)
        aux = np.zeros((4, n), dtype=np.int64)
        row = 0
        for r in sites:
            for d in range(4):
                for e in range(d + 1, 4):
                    for key, sgn in (
                        ((r, d), 1),
                        ((advance(r, d), e), phase[d] if r[d] == 2 else 1),
                        ((advance(r, e), d), -phase[e] if r[e] == 2 else -1),
                        ((r, e), -1),
                    ):
                        if key in maplink:
                            curl[row, maplink[key]] += sgn
                    row += 1
                y = r
                z = 1
                for _ in range(3):
                    if (y, d) in maplink:
                        aux[d, maplink[y, d]] += z
                    if y[d] == 2:
                        z = phase[d]
                    y = advance(y, d)
        return np.concatenate((curl, aux * pow(81, -1, prime) % prime)) % prime

    def slot(x):
        return slice(4 * idx[x], 4 * idx[x] + 4)

    def green(phase):
        """Invert all fine spin, hopping, seam and forest-average blocks in this fiber."""
        dw = np.eye(324, dtype=np.int64) * (mass + 4)
        for r in sites:
            for d in range(4):
                z = phase[d] if r[d] == 2 else 1
                y = advance(r, d)
                minus, plus = proj[d]
                dw[slot(r), slot(y)] -= z * minus
                dw[slot(y), slot(r)] -= pow(z, -1, prime) * plus
        return inverse(dw + mm(q.T, q, prime), prime)

    g = green(phase)
    left, right = mm(q, g, prime), mm(g, q.T, prime)
    total = np.zeros((4, 4), dtype=np.int64)
    triple = mm(mm(gam[1], gam[2], prime), gam[3], prime)
    total_pairs = 0
    for counter, cell in enumerate(cells, 1):
        gauge = tuple(pow(z, j, prime) for z, j in zip(coarse, cell))
        internal = tuple(z * zi % prime for z, zi in zip(phase, dual(gauge)))
        grad = gradient(gauge)
        cov = inverse(mm(gradient(dual(gauge)).T, grad, prime), prime)
        gi = g if internal == phase else green(internal)
        # Each vertex has two endpoints. Contract the left/right external
        # waves separately, retaining all fine spin entries and Bloch phases.
        rs = np.zeros((n, 324, 4), dtype=np.int64)
        ls = np.zeros((n, 2, 4, 4), dtype=np.int64)
        endpoint = np.empty((n, 2), dtype=np.int64)
        tad = np.zeros((4, 4), dtype=np.int64)
        for a, (r, d) in enumerate(links):
            y = advance(r, d)
            z = phase[d] if r[d] == 2 else 1
            zi = internal[d] if r[d] == 2 else 1
            minus, plus = proj[d]
            pm = mm(left[:, slot(r)], minus, prime)
            pp = mm(left[:, slot(y)], plus, prime)
            ls[a, 0] = -zi * pm % prime
            ls[a, 1] = pow(z, -1, prime) * pp % prime
            endpoint[a] = [idx[y], idx[r]]
            rs[a, slot(r), :] = -z * mm(minus, right[slot(y), :], prime) % prime
            rs[a, slot(y), :] = (
                pow(zi, -1, prime) * mm(plus, right[slot(r), :], prime) % prime
            )
            tad += cov[a, a] * (
                z * mm(pm, right[slot(y), :], prime)
                + pow(z, -1, prime) * mm(pp, right[slot(r), :], prime)
            )
        contracted = mm(cov, rs.reshape(n, -1), prime).reshape(n, 324, 4)
        exch = np.zeros((4, 4), dtype=np.int64)
        for a in range(n):
            for j in range(2):
                rr = 4 * endpoint[a, j]
                exch += mm(ls[a, j], mm(gi[rr : rr + 4], contracted[a], prime), prime)
        if check_pairs:
            # Independently project each (edge,edge) term before the
            # covariance contraction, including the full spin trace.
            gi_blocks = gi.reshape(81, 4, 81, 4).transpose(0, 2, 1, 3)
            edge_nums = np.arange(n)
            rs_blocks = rs.reshape(n, 81, 4, 4)
            pair_sum = 0
            for j in range(2):
                lblocks = (-triple @ ls[:, j]) % prime
                for k in range(2):
                    blocks = gi_blocks[endpoint[:, j, None], endpoint[None, :, k]]
                    rblocks = rs_blocks[edge_nums, endpoint[:, k]]
                    products = (
                        ((lblocks[:, None] @ blocks) % prime) @ rblocks[None, :]
                    ) % prime
                    pair_sum += int(np.sum(cov * np.trace(products, axis1=2, axis2=3)))
            tr_tad = int(np.trace(mm(-triple, tad, prime)))
            cheq = (3 * tr_tad + 6 * pair_sum) % prime
            direct = int(np.trace(mm(-triple, 3 * tad + 6 * exch, prime))) % prime
            assert cheq == direct
            total_pairs = (total_pairs + cheq) % prime
        total = (total + 3 * tad + 6 * exch) % prime
        if progress:
            print(counter, cell, flush=True)
    total = total * pow(len(cells), -1, prime) % prime
    out = []
    for mask in range(16):
        cliff = eye.copy()
        for d in range(4):
            if mask >> d & 1:
                cliff = mm(cliff, gam[d], prime)
        degree = mask.bit_count()
        dagger = (-1) ** (degree * (degree - 1) // 2) * cliff
        out.append(int(np.trace(mm(dagger, total, prime)) * pow(4, -1, prime) % prime))
    if check_pairs:
        assert out[14] == total_pairs * pow(4 * len(cells), -1, prime) % prime
    return out


if __name__ == "__main__":
    import argparse
    import resource
    import sys
    import time

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coarse", nargs=4, type=int, default=[2, 3, 3, 2])
    parser.add_argument("--prime", type=int, default=193)
    parser.add_argument("--mass", type=int, default=0)
    parser.add_argument("--progress", action="store_true")
    parser.add_argument("--check-pairs", action="store_true")
    parser.add_argument("--resources", action="store_true")
    args = parser.parse_args()
    started = time.monotonic()
    result = run(args.coarse, args.prime, args.mass, args.progress, args.check_pairs)
    certified = {
        ((2, 3, 3, 2), 97): 15,
        ((2, 3, 3, 2), 193): 149,
        ((6, 3, 3, 2), 193): 120,
        ((2, 5, 5, 5), 401): 60,
        ((5, 5, 5, 5), 401): 32,
    }
    key = (tuple(args.coarse), args.prime)
    if args.mass == 0 and key in certified:
        assert result[14] == certified[key]
        assert all(result[i] == 0 for i in (7, 11, 13, 15))
        print(
            f"PASS: projected spatial triple {result[14]} modulo {args.prime} "
            f"on {tuple(args.coarse)}, with all four reflection-forbidden masses zero."
        )
    else:
        print(result)

    if args.resources:
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        divisor = 1024**2 if sys.platform == "darwin" else 1024
        print(
            f"{time.monotonic() - started:.2f} seconds, {rss / divisor:.1f} MiB peak RSS"
        )
