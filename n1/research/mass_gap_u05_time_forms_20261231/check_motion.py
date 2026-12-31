"""Rounding and localization checks with mixed signs and equal original times."""
from fractions import Fraction as Q
from itertools import product
import math


def main():
    rng = (-Q(13, 3), -Q(1, 18), Q(1, 7), Q(17, 6))
    cases = wrong = 0
    for y in product(rng, repeat=4):
        for a in (Q(3, 16), Q(1, 48), Q(1, 333), Q(1, 8192)):
            # Lattice 3 maps to Euclidean 0. Negative displacements round down.
            step = [math.floor(y[(i+1) % 4]/a) for i in range(4)]
            e = [step[(i-1) % 4]*a-y[i] for i in range(4)]
            if not all(-a < h <= 0 for h in e) or sum(h*h for h in e) > 4*a*a:
                raise SystemExit("FAIL signed floor")
            wrong += int(any(abs(step[i]*a-y[i]) > a for i in range(4)))
            cases += 1
    if wrong < cases//2:
        raise SystemExit("FAIL missing axis permutation control")

    # Three distinct space points. Two have equal time before localization.
    spatial = (0., 2., -3.)
    time = (0., 0., 1.)
    offsets = [i/8 for i in range(-7, 8)]
    cuts = [math.exp(1-1/(1-x*x)) for x in offsets]
    weights = [x/sum(cuts) for x in cuts]

    def value(x):
        dist = sum((x[i]-x[i-1])**2+(spatial[i]-spatial[i-1])**2 for i in range(3))
        return 1j*math.exp(-dist/50.)*(1+0.05*sum(x))

    base = value(time)
    direction = base.conjugate()/abs(base)
    if base.real != 0. or (direction*base).real <= 0.:
        raise SystemExit("FAIL purely imaginary witness")
    defects = []
    grid = tuple(product(range(len(cuts)), repeat=3))
    for k in range(3, 12):
        p = 2.**(-k)
        centers = [t+i*p for i, t in enumerate(time)]
        if any(centers[i]+p/4 >= centers[i+1]-p/4 for i in range(2)):
            raise SystemExit("FAIL strict support separation")
        mass = 0.
        for ids in grid:
            x = [c+offsets[j]*p/4 for c, j in zip(centers, ids)]
            probe = (direction*value(x)).real
            if probe < abs(base)/2:
                raise SystemExit("FAIL directional real part")
            # Each time difference changes by at most 2.5p. Its square
            # changes by at most 2.5p*(2+2.5p), giving a total defect below p.
            if abs(probe-abs(base)) > p:
                raise SystemExit("FAIL localization modulus")
            mass += probe*math.prod(weights[j] for j in ids)
        defects.append(abs(mass-abs(base)))
    if any(x > 2.**(-k) for k, x in enumerate(defects, 3)) or defects[-1] > 1.e-4:
        raise SystemExit(f"FAIL shrinking localization {defects}")
    print(f"PASS {cases} rational shifts, {wrong} wrong alignments detected, "
          f"{len(grid)*len(defects)} local samples, final error {defects[-1]:.3g}")


if __name__ == "__main__":
    main()
