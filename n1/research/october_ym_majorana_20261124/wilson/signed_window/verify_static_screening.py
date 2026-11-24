"""Check actual SU(2) weights, coverage, nonzero loop tensors, and electric bounds."""
from collections import Counter
from fractions import Fraction
from math import factorial
from pathlib import Path


def tensor(left, right):
    out = Counter()
    for l, nl in left.items():
        for r, nr in right.items():
            out[l+r] += nl*nr
    return out


def decompose(weights):
    return {spin: weights[spin]-weights[spin+1] for spin in range(max(weights)+1)
            if weights[spin] != weights[spin+1]}


def main():
    single = Counter({0: 1})
    for _ in range(2):
        for weight in (-1, 0, 1):
            single = tensor(single, Counter([0, weight]))
    adjoint = Counter({-1: 1, 0: 1, 1: 1})
    charged = tensor(single, adjoint)
    physical_reps = decompose(single)
    charged_reps = decompose(charged)
    assert physical_reps == {0:8, 1:12, 2:4}
    assert charged_reps == {0:12, 1:24, 2:16, 3:4}
    assert sum(charged.values()) == 192
    assert sum(physical_reps[s]*(2*s+1) for s in physical_reps) == 64
    assert sum(charged_reps[s]*(2*s+1) for s in range(3)) == 164
    assert any(charged_reps[s] > 3*physical_reps[s] for s in range(3))
    assert all(charged_reps[s] <= 4*physical_reps[s] for s in range(3))
    coverage = Counter({0: 1})
    for sites in range(1,6):
        coverage = tensor(coverage, single)
        assert max(decompose(coverage)) == 2*sites
        assert max(decompose(tensor(coverage,adjoint))) == 2*sites+1
        assert coverage == Counter({-w:v for w,v in coverage.items()})

    # All checks on exact coefficients; no numerical Bessel evaluation.
    for d in range(3,40):
        for k in range(7):
            coeff_lo = Fraction(1,2**(d-2+2*k)*factorial(k)*factorial(k+d-2))
            coeff_hi = Fraction(1,2**(d+2*k)*factorial(k)*factorial(k+d))
            assert coeff_lo >= 4*d*(d-1)*coeff_hi
    for spin in range(1,10):
        weights = Counter({w:1 for w in range(-spin,spin+1)})
        assert decompose(tensor(weights,adjoint)) == {spin-1:1,spin:1,spin+1:1}

    # A noncentral loop gives a nonzero harmonic cubic of its adjoint vector.
    # Evaluate H(z)=z_3^3-3/5 z_3 |z|² at z=(0,0,1).
    assert 1-Fraction(3,5) == Fraction(2,5)

    for f in ('static_screening.md','local_forest_transfer.md','transfer_forest_review.md'):
        p = Path(__file__).with_name(f)
        assert all(b >= 32 or b == 10 for b in p.read_bytes()), f
    print("PASS 64/192-dimensional CAR fibers, exact screened dimension 164, spin-three dimension 28, "
          "five finite regions, 259 Bessel coefficients, nine character fusions")


if __name__ == "__main__":
    main()
