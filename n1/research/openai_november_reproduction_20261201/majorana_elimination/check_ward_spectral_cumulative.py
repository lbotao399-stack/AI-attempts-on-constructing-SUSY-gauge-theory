"""Exact AP neutral-block moments and signed spectral bands on the 36^4 pulse."""
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_winding_origins import add, difference, times

N = 36
t = N // 3
mass = Fraction(-1, 2592)
a = Fraction(5, 2) + mass
diagonal = a*a + Fraction(7, 4)
b = Fraction(1, 2)


def point(value):
    return (Fraction(value), Fraction(value))


def scale(value, interval):
    return times(point(value), interval)


def ward_rows(j):
    # The source-wide common s*epsilon^2 has been removed. Keep both
    # neighbors in the spin trace even when j is spectrally truncated.
    def scalar(lag):
        return difference(scale(2*a, j[lag]), add(j[lag-1], j[lag+1]))

    def vector(lag):
        return difference(j[lag-1], j[lag+1])

    chi = (scale(2, scalar(t)), scale(2, vector(t)))
    mixing = (
        scale(Fraction(-1, 4*N), difference(vector(t+1), scale(b, vector(t-1)))),
        scale(Fraction(1, 4*N), difference(scalar(t+1), scale(b, scalar(t-1)))),
    )
    current = (
        difference(difference(vector(t+1), vector(t-1)), mixing[0]),
        difference(difference(scalar(t+1), scalar(t-1)), mixing[1]),
    )
    return chi, mixing, current


def inverse_column():
    # Solve diagonal*J(i)-a*(J(i-1)+J(i+1))=delta(i,0), J(N)=-J(0).
    coeff = [Fraction(1), diagonal/(2*a)]
    rhs = [Fraction(0), -1/(2*a)]
    for _ in range(1, N):
        for seq in (coeff, rhs):
            seq.append(diagonal/a*seq[-1]-seq[-2])
    j0 = -rhs[N]/(1+coeff[N])
    return [point(c*j0+r) for c, r in zip(coeff, rhs)]


def positive_moments():
    # At moment j>=1 the inverse cancels and K^(j-1) is a Laurent polynomial.
    _, full_mixing, _ = ward_rows(inverse_column())
    kernel = [Fraction(i == 0) for i in range(N)]
    for order in range(1, t+1):
        rows = ward_rows([point(value) for value in kernel])
        if order <= t-2:
            assert all(entry == point(0) for row in rows for entry in row)
        elif order == t-1:
            assert all(entry == point(0) for entry in rows[0])
            assert det(full_mixing, rows[2])[0] > 0
        elif order == t:
            assert det(rows[0], full_mixing)[0] > 0
        left = [-kernel[-1], *kernel[:-1]]
        right = [*kernel[1:], -kernel[0]]
        kernel = [diagonal*x-a*(u+v) for x, u, v in zip(kernel, left, right)]


def chebyshev_values(y, degree):
    values = [point(1), y]
    for _ in range(1, degree):
        values.append(difference(scale(2, times(y, values[-1])), values[-2]))
    return values


def chebyshev_at(y):
    # Evaluate T_(N/2) at a dyadic rational with integer arithmetic.
    numerator, denominator = y.as_integer_ratio()
    prev, curr = 1, numerator
    for _ in range(1, N//2):
        prev, curr = curr, 2*numerator*curr-denominator**2*prev
    return curr


def spectral_nodes():
    grid = [Fraction(k, 128) for k in range(-128, 129)]
    roots = []
    for lo, hi in zip(grid, grid[1:]):
        initial = chebyshev_at(lo)
        assert initial
        if initial*chebyshev_at(hi) >= 0:
            continue
        for _ in range(104):
            mid = (lo+hi)/2
            value = chebyshev_at(mid)
            assert value
            if value*initial > 0:
                lo = mid
            else:
                hi = mid
        roots.append((lo, hi))
    assert len(roots) == N//2
    return reversed(roots)  # increasing singular value squared


def signed(interval):
    lo, hi = interval
    assert lo > 0 or hi < 0, "spectral sign unresolved"
    return 1 if lo > 0 else -1


def det(left, right):
    return difference(times(left[0], right[1]), times(left[1], right[0]))


def variations(signs):
    return sum(u != v for u, v in zip(signs, signs[1:]))


def check_spectrum():
    chi, mixing, current = ward_rows(inverse_column())
    totals = [det(mixing, current), det(chi, mixing)]
    assert all(lo == hi < 0 for lo, hi in totals)
    bands = [[], []]
    for y in spectral_nodes():
        x = difference(point(diagonal), scale(2*a, y))
        assert x[0] > 0
        factor = (2/(N*x[1]), 2/(N*x[0]))
        j = [times(value, factor) for value in chebyshev_values(y, t+2)]
        cut_chi, _, cut_current = ward_rows(j)
        bands[0].append(det(mixing, cut_current))
        bands[1].append(det(cut_chi, mixing))
    results = []
    for atoms, total in zip(bands, totals):
        prefix = point(0)
        tail_signs = [signed(total)]
        tv = point(0)
        for index, atom in enumerate(atoms):
            prefix = add(prefix, atom)
            tv = add(tv, scale(signed(atom), atom))
            if index+1 < len(atoms):
                tail_signs.append(signed(difference(total, prefix)))
        assert prefix[0] <= total[0] <= prefix[1]
        ratio = scale(1/abs(total[0]), tv)
        integer = ratio[0] // 1
        assert integer == ratio[1] // 1
        results.append((variations(list(map(signed, atoms))), variations(tail_signs), integer))
    return results


if __name__ == "__main__":
    positive_moments()
    result = check_spectrum()
    assert result == [(11, 11, 109341), (12, 12, 155674)]
    print("P, delta (atom alternations, tail alternations, floor(TV/|total|)):", result)
