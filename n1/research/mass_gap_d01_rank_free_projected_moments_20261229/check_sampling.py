"""Exact checks of cell selection, signed compression and one extra direction."""
from itertools import combinations, product
from random import Random


def check(ok, why):
    if not ok:
        raise ValueError(why)


def sq(x):
    return sum(v*v for v in x)


def signs(rng):
    cases = 0
    # Each vector stacks all output columns. One sign per domain block
    # is shared by all columns in that block.
    for cells in range(1, 7):
        for k in range(1, 5):
            for _ in range(10):
                stack = [tuple(rng.randrange(-4, 5) for _ in range(3*k)) for _ in range(cells)]
                trace = sum(map(sq, stack))
                def energy(e):
                    return sq(sum(a*b for a, b in zip(e, col, strict=True))
                              for col in zip(*stack, strict=True))

                values = [energy(e) for e in product((-1, 1), repeat=cells)]
                check(sum(values) == (1 << cells)*trace, "sign average")
                check(min(values) <= trace <= max(values), "sign bound")
                cases += 1
    return cases


def shifts():
    # One side of length 8 in each periodic direction. Half-open
    # interiors include exact boundary sites. Repeat at two periods.
    n = 0
    for period in (8, 16):
        half = period//2
        for x in product(range(period), repeat=4):
            choices = [tuple(s for s in (0, half)
                             if period//4 <= (j-s) % period < 3*period//4) for j in x]
            check(all(len(c) == 1 for c in choices), ("partition", x))
            n += 1
    return n


def sampling(rng):
    # V consists of functions constant on each parity class of 16 sites.
    # After any four deleted sites at least half the squared mass remains,
    # for every vector in V. Site spacing is larger than all exclusion
    # radii. Site zero will carry the exceptional direction.
    sites = range(16)
    for omit in combinations(sites, 4):
        for parity in (0, 1):
            left = sum(i not in omit and i % 2 == parity for i in sites)
            check(2*left >= 8, ("escape", omit, parity))
    unit = 1 << 18
    # Norm off site zero is below epsilon for m0 = 4, nu = 1/2.
    check(15*(16*5*2**8)**2 < unit**2, "extra direction tail")
    cases = mixed = 0
    for r in (1, 2, 3):
        for forbidden in ((1,), (2,), (3,)):
            for flavor in range(6):
                # T0 and the coefficient in each possible position of l
                # depend only on parities of the remaining coordinates.
                a = [rng.randint(-3, 3) for _ in range(1 << r)]
                b = [[rng.randint(-3, 3) for _ in range(1 << (r-1))] for _ in range(r)]
                if flavor == 0:
                    a = [0]*len(a)
                if flavor == 1:
                    b = [[0]*len(row) for row in b]
                full = observed = 0
                for y in product(sites, repeat=r):
                    index = sum((v % 2) << j for j, v in enumerate(y))
                    t = a[index]*unit
                    for j, v in enumerate(y):
                        minor = (index % (1 << j)) + ((index >> (j+1)) << j)
                        t += b[j][minor]*(unit if v == 0 else (-1)**v)
                    full += t*t
                    if len(set(y)) == r and set(y).isdisjoint(forbidden):
                        observed += t*t
                check(full <= 2**(4*r)*(2+8*r)**2*observed, ("exception", full, observed))
                check(full == 0 or observed > 0, "invisible exception")
                mixed += int(0 < observed < full)
                cases += 1
    check(mixed >= 30, "trivial separation")
    return cases, mixed


def promotion():
    # All tests use the squared inequality; r = sqrt(R) need not be rational.
    count = 0
    for inv in (1, 2, 3, 7):
        for boxes in (1, 16, 100, 1600):
            for degree in (1, 2, 3, 7, 11):
                cutoff = 32*boxes*(2*degree+2)*inv**2
                for rank in (cutoff, cutoff+1, cutoff*cutoff+3):
                    lower = rank - 16*boxes*(2*degree+2)*inv**2
                    check(2*lower >= rank, "trim")
                    # D=64*H*inv^4, G=2D; worst allowed width.
                    d = 64*inv**4
                    cost = (2*d)**2*boxes*(rank+degree+1)
                    gain = (d//(32*inv**4))**2*rank
                    check(cost <= 128**2*boxes*inv**8*gain, "promotion ratio")
                    count += 1
    return count


if __name__ == "__main__":
    rng = Random(664920)
    runs = signs(rng)
    count, mixed = sampling(rng)
    print(f"PASS {runs} sign averages, {shifts()} grid points, {count} extra-direction tensors "
          f"({mixed} strict restrictions), {promotion()} rank and price tests")
