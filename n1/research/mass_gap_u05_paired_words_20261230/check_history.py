"""Independent finite checks of cell offsets, link noise and ordered products.

Quadrature here is solely for the noise on four independent Haar links.
It supplies no comparison between the two lattice theories.
"""
from itertools import combinations, product
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from scipy.linalg import expm
from scipy.special import iv


def require(p, detail):
    if not p:
        raise RuntimeError(detail)


def cells():
    # Arbitrary complex jets on finite sets of distinct sampling points.
    # Index data by lattice axes, and the derivative table by continuum axes.
    cases, sites = 0, 0
    bad = dict.fromkeys(["orientation", "center", "axis", "conjugate"], 0)
    rng = np.random.default_rng(20892102)

    def draw(size):
        return rng.integers(-6, 7, size) + 1j*rng.integers(-6, 7, size)

    for m in [1, 3, 5]:
        r, n = m//2, 2*m
        x = np.indices((n,)*4).reshape(4, -1)
        for mu in range(4):
            a = (mu-1) % 4
            shift = x.copy()
            shift[a] -= r
            flip = x.copy()
            flip[a] = n-1-x[a]
            coarse = x.copy()
            coarse[a] = n-m-x[a]
            require(np.array_equal((shift[:, np.ravel_multi_index(flip, (n,)*4)] -
                                    np.where(np.arange(4)[:, None] == a,
                                             n-m-shift, shift)) % n, np.zeros_like(x)),
                    "anchor transport")
            # The kernel has period m in all directions. Check both a
            # pointwise reflection and the full m^4 cell average.
            for gamma in [(), (0,), (1, 3), (3, 0, 0), (2, 1, 1, 0), (a,), (a, a)]:
                z = draw((m,)*4)
                signs = (-1)**gamma.count(a)
                label = (signs * z.conj())[tuple(coarse % m)]
                aligned = z[tuple(shift % m)]
                mirrored = label[np.ravel_multi_index(tuple(shift % n), (n,)*4)]
                perm = np.ravel_multi_index(tuple(flip), (n,)*4)
                require(np.array_equal(mirrored[perm], signs * aligned.conj()), "mirror")
                # At the half-shifted sample the coordinate is x+1/2.
                # Derivatives of the reflected test are indexed with the
                # continuum axis mu, according to the lattice convention.
                jet = draw((n,)*4)
                coords = np.roll(2*x+1-n, 1, axis=0)
                coords[mu] *= -1
                image = (np.roll(coords, -1, axis=0)+n-1)//2
                sign_test = (-1)**tuple((j+1) % 4 for j in gamma).count(mu)
                ref = sign_test * jet[tuple(image)].conj()
                jet = jet.flatten()
                rhs = (jet @ aligned).conj()
                require(ref @ mirrored == rhs, "sampled scalar")
                require(ref.sum() * mirrored.sum() ==
                        (jet.sum() * aligned.sum()).conj(), "averaged scalar")
                offsets = np.indices((m,)*4).reshape(4, -1)
                directions = np.array([1, -1, -1, 1])[:, None]
                selected = np.arange(0, x.shape[1], max(1, x.shape[1]//13))
                packed = (x[:, selected, None] + (directions*offsets)[:, None]) % m
                require(np.all(z[tuple(packed)].sum(axis=1) == z.sum()), "cell residues")
                bad["orientation"] += int(jet[perm].conj() @ mirrored != rhs)
                bad["center"] += int(ref @ label != rhs)
                bad["axis"] += int(((-1)**gamma.count(mu) * jet[perm].conj()) @ mirrored != rhs)
                bad["conjugate"] += int(ref @ mirrored.conj() != rhs)
                cases += 1
                sites += x.shape[1]
    require(min(bad.values()) > 0, bad)
    print(f"PASS {cases} scalar tests on {sites} site entries")
    print("Negative controls " + ", ".join(f"{k} {v}" for k, v in bad.items()))


def noise():
    # Haar SU(2) trace/2 has density 2 sqrt(1-x^2)/pi. A right
    # translation by any fixed predictor preserves this law.
    j = np.arange(1, 25)
    t = np.pi * j / 25
    price = 1-np.cos(t)
    weights = 2*np.sin(t)**2/25
    arrays = np.ix_(*([price]*4))
    cost = sum(arrays)
    measure = np.prod(np.stack(np.broadcast_arrays(*np.ix_(*([weights]*4)))), axis=0)

    def density(b):
        normal = np.exp(-b)*2*iv(1, b)/b if b else 1
        require(abs(weights @ np.exp(-b*price) - normal) < 2e-12, "normal")
        law = np.exp(-b*cost)/normal**4
        require(abs(np.sum(measure*law)-1) < 3e-12, "product")
        return law

    worst = 0.
    trials = 0
    pairs = [(-1.8, -1.7), (-.05, .05), (0., 0.), (0., .3), (1., 1.03), (1., 2.5)]
    for kappa, (beta, gamma) in product([0., .09, .5, 1.1], pairs):
        p, q = density(kappa*beta), density(kappa*gamma)
        radius = 8*kappa*abs(beta-gamma)
        require(np.max(abs(np.log(p)-np.log(q))) <= radius+1e-12, "likelihood ratio")
        distance = np.sum(measure*abs(p-q))
        require(distance <= radius+1e-12, "L1")
        if radius:
            worst = max(worst, distance/radius)
        trials += 1
    require(worst > 0, "no variation detected")
    print(f"PASS {trials} pairs of four-link laws, largest L1/allowance {worst:.4g}")


def packing():
    rng = np.random.default_rng(16861913)
    norm = lambda a: np.linalg.norm(a, 2)
    eye = np.eye(3)

    def draw(x):
        a = rng.normal(size=(3, 3))+1j*rng.normal(size=(3, 3))
        return a*x/norm(a)

    def mul(w, factors):
        p = eye
        for j in w:
            p = p @ factors[j]
        return p

    reverse, worst, trials = 0., 0., 0
    for eps, count in product((0., .001, .1, .95), range(1, 8)):
        # An overlapping family with order allowed to depend on its support.
        terms = [rng.permutation(w) for d in range(count+1)
                 for w in combinations(range(count), d)
                 if all(y > x+1 for x, y in zip(w, w[1:]))]
        x = [draw(.12) for _ in range(count+1)]
        y = [a+draw(.03*eps) for a in x]
        budget = np.exp(.18*(count+1))

        def output(factors, backwards=False):
            return expm(factors[-1]) @ sum(mul(w[::-1] if backwards else w, factors) for w in terms)

        f, g = output(x), output(y)
        require(max(norm(f), norm(g)) <= budget, "size")
        require(norm(f-g) <= budget*eps+2e-14, "distance")
        if eps:
            worst = max(worst, norm(f-g)/(budget*eps))
        reverse = max(reverse, norm(f-output(x, True)))
        trials += 1
    require(worst > 0 and reverse > .001, "order not exercised")
    print(f"PASS {trials} noncommuting sums, largest relative charge {worst:.4g}, "
          f"reversed order error {reverse:.4g}")


if __name__ == "__main__":
    cells()
    noise()
    packing()
