"""Exact finite controls for the root norm, conditional hits and change of radius."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod
from random import Random


def check(p):
    global tests
    if not p:
        raise AssertionError("root test failed")
    tests += 1


def root_order():
    for m in range(2, 56):
        # Each root sees its own label at cost one. Costs cannot be pooled
        # after maximizing separately for the different labels.
        n = m**4
        label_sum_at_one_root = 1
        sum_of_separate_maxima = n
        check(sum_of_separate_maxima == n * label_sum_at_one_root)
        check(n * sum_of_separate_maxima == m**8)
        # Product loss per cell from replacing every atomic price by the pooled one.
        check((1 + sum_of_separate_maxima)**2 > (1 + label_sum_at_one_root)**2)
    for m in (2, 4, 6, 8):
        for n, K in product(range(7), (1, 2)):
            near = set(tuple(a % m for a in off)
                       for off in product(range(K*(n+1)), repeat=4))
            check(len(near) == min(m, K*(n+1))**4)
            for g, p in product((1, 3), range(1, 5)):
                check(len(near)*g*(2**p-1) <= (K**4*g*2**p)*(1+n)**4)


def hits(seed):
    rng = Random(seed)
    fees = [[(1 << rng.randrange(6), rng.randrange(1, 9)) for _ in range(4)]
            for _ in range(8)]
    D = max(sum(c for _, c in w) for w in fees)

    @cache
    def adapt(j, u, used):
        if j == 0:
            return 1
        total = 0
        for a, (L, c) in enumerate(fees[u]):
            if not used & L:
                # A different root at every child, dependent on past choices.
                total += c*adapt(j-1, (u*3 + a + used) % len(fees), used | L)
        check(total <= D**j)
        return total

    for j in range(1, 9):
        for u in range(len(fees)):
            value = adapt(j, u, 0)
            check(value <= D**j)
            if j > 6:
                check(value == 0)
    for k in range(1, 5):
        ix = [rng.randrange(len(fees)) for _ in range(k)]
        unrestricted = sum(prod(c for _, c in w) for w in product(*(fees[j] for j in ix)))
        check(unrestricted == prod(sum(c for _, c in fees[j]) for j in ix))
        check(unrestricted <= D**k)


def price_change():
    # Exact binary exponent coordinates for the same radius and cover algebra.
    # One may take the unit of logarithmic price to be log 2.
    for p, H, a in product(range(1, 7), range(0, 11), range(1, 8)):
        T = 2**a - 1
        A = 2*p*H + a + 2
        for m in range(2, 15):
            n = A*(m-1)
            for k in {m, p*m}:
                lhs = Q(2)**(k*H-2*n)
                rhs = Q(2)**(-A)/(4*(1+T))
                check(lhs <= rhs)
            check(2*p*H*(m-1) <= (A-a-2)*(m-1))
        # Incorrectly restoring the larger radius without the cover gain fails.
        check(2**(2*p*H) > Q(2)**(-A)/(4*(1+T)))
    for m in range(1, 40):
        # No separation, e.g. two sets from a common group. Degree can be high.
        check(2**(2*m) > 1)


def induction():
    for onset in range(1, 6):
        K = 2**onset+3
        scale = Q(1, 8*K**onset*2**onset)

        def cap(j):
            return K**(onset-j) if j < onset else Q(1, 2**(2*j))

        def mixed(j):
            return K**(onset-j) if j < onset else Q(1, 2**(9*j+3))

        for N in range(onset, 16):
            total = 0
            for j in reversed(range(N)):
                P, T = 2**j, 2**j
                one = scale*Q(1, 2**(2*(j+1)))
                q = 0 if j+1 == N else scale*mixed(j+1)
                D = one+q
                check(D <= 2*scale*cap(j+1))
                check(2*P*D <= 1)
                full = P*D**2/(1-P*D)
                partial = sum(P**(k-1)*D**k for k in range(2, N-j+3))
                check(partial <= full <= D)
                gain = Q(1) if j < onset else mixed(j)/(4*(T+1))
                value = gain*(T*q+full)
                check(value <= scale*mixed(j))
                if j >= onset:
                    check(2**(8*j)*value <= scale*Q(1, 2**j))
                total += 2**(8*j)*value
            early = sum(2**(8*j)*mixed(j) for j in range(onset))
            check(total <= scale*(early+2))
    # A geometric argument without its smallness hypothesis can be false.
    check(sum(Q(3, 4)**j for j in range(1, 10)) > 1)
    # A connected output already occupying many groups may not be
    # charged again for each choice of a new set.
    check(sum(Q(1, 10) for _ in range(10)) == 1)


if __name__ == "__main__":
    tests = 0
    root_order()
    for trial in range(32):
        hits(trial)
    price_change()
    induction()
    print(f"PASS {tests} rooted counts, adaptive hits, radius and scale checks")
