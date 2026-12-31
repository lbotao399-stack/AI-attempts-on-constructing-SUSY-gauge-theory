"""Exact checks for the half-step argument with noncommuting ordered factors."""

from fractions import Fraction as Q
from math import comb


def require(test, message):
    if not test:
        raise SystemExit("FAIL " + str(message))


def mul(a, b):
    return (a[0]*b[0]+a[1]*b[2], a[0]*b[1]+a[1]*b[3],
            a[2]*b[0]+a[3]*b[2], a[2]*b[1]+a[3]*b[3])


def read(word):
    a = (1, 0, 0, 1)
    for x in word:
        a = mul(a, x)
    return a[1]-2*a[2]+a[0]


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def marks(x):
    f = (4*x*(1-x))**10
    g = x*f
    return [(f, g, 0, f), (f-g, 0, f, 0), (0, 2*f, g, g)]


def profile(n):
    # One full translation is two half steps. Choose the same matrix entry
    # functional for every mark tuple, with an a^(-3) loss on the average.
    values = [marks(Q(j, 2*n)) for j in range(2*n)]
    base = [read(w) for w in values]
    for j, word in enumerate(values):
        nxt = values[(j+1) % (2*n)]
        change = sum(read(word[:i]+[sub(nxt[i], x)]+nxt[i+1:])
                     for i, x in enumerate(word))
        require(change == read(nxt)-read(word), "ordered telescoping")
    require(any(z != read(w[::-1]) for z, w in zip(base, values)), "commuting fixture")
    f = [n**2*sum(base[(2*k+j) % (2*n)] for k in range(n)) for j in range(15)]
    require(f[0] == f[2] and f[0] != f[1], "two-step periodicity")
    diff = f[1]-f[0]
    for d in range(1, 15):
        high = sum((-1)**(d-j)*comb(d, j)*f[j] for j in range(d+1))
        require(high == (-2)**(d-1)*diff, "alternation")
    return abs(diff)


def run():
    n_values = [8, 16, 32, 64]
    errors = [profile(n) for n in n_values]
    require(all(y*2**8 < x for x, y in zip(errors, errors[1:])), "insufficient gain")
    # Periodicity by itself does not remove a cutoff-dependent alias.
    for n in n_values:
        alias = [sum((-1)**(2*k+j) for k in range(n))//n for j in range(3)]
        require(alias[0] == alias[2] and alias[0]-alias[1] == 2, "alias control")
    print("PASS ordered telescoping and differences 1 through 14, alias control",
          " ".join(f"{float(x):.2g}" for x in errors))


if __name__ == "__main__":
    run()
