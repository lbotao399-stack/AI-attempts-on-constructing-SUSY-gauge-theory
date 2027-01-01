"""Exact finite controls for corrected_ward_energy_jan01.md, §§2–5.

Issue #305, E15.2/E16.2, Li Botao, operator. OpenAI Codex GPT-6.
Input c0acad9ce14bbab6b79b84128e6fcccfd19fa138, 1 January 2027.
These checks concern the source algebra and powers, not analytic estimates.
"""
from fractions import Fraction as Q
from itertools import combinations, product


def histories(k):
    # Each generator records its origin and ordered physical indices.
    # Full zeta and the word of exterior singles have the same index set.
    indices = tuple(range(k))
    for size in range(k + 1):
        for inside in combinations(indices, size):
            word = []
            if inside:
                word.append(("zeta" if size == k else "sigma", inside))
            word += [("outer", (i,)) for i in indices if i not in inside]
            yield tuple(word)


def sign(order, parity):
    return (-1)**sum(parity[i]*parity[j] for p, i in enumerate(order)
                     for j in order[p+1:] if i > j)


def check_sources():
    count = 0
    for k in range(1, 8):
        words = list(histories(k))
        assert len(set(words)) == len(words) == 2**k
        full = sorted(i for _, block in words[-1] for i in block)
        split = sorted(i for _, block in words[0] for i in block)
        assert full == split and words[-1] != words[0]
        for word in words:
            assert sum(origin == "sigma" for origin, _ in word) <= 1
            order = [i for _, block in word for i in block]
            assert sorted(order) == list(range(k))
            for parity in product(range(2), repeat=k):
                # Reverse generator order before projection or reverse blocks
                # of original slots afterwards. Internal order stays fixed.
                grades = [sum(parity[i] for i in block) % 2 for _, block in word]
                rev = [i for _, block in reversed(word) for i in block]
                assert sign(order, parity)*sign(list(reversed(range(len(word)))),
                                                grades) == sign(rev, parity)
                count += 1
            for theta, level, stop in product((Q(299, 100), Q(649, 100), Q(799, 100)),
                                              range(2, 8), (1, 2)):
                # Logarithms in the same base. The common k powers of rho
                # cancel. The -10 cost applies to each generator, once.
                complete = (level-stop)*(theta-Q(1, 200))
                gain = {"zeta": complete, "outer": level*theta, "sigma": 0}
                exponent = sum(gain[o]-10*stop for o, _ in word)
                assert exponent >= complete-10*k*stop
                # Collapsing onto the microscopic monomial would force an
                # outer weight strictly above the guaranteed tuned one.
                assert k*level*theta > complete
    print("PASS: distinct cluster histories and graded projections", count)


def check_powers():
    eps = Q(1, 100)
    assert Q(1, 2)-Q(1, 20) == Q(9, 20)
    assert -1+3*eps/2 < 0
    assert -Q(5, 2)+eps+2*Q(1, 100) <= -1
    assert 1-3*eps/2-Q(1, 100) > 0
    count = 0
    for top, K, K1 in product((Q(6), Q(13, 2), Q(7)), range(1, 18), range(1, 18)):
        ell = max(K+1, K1+1, 7*K1+6*(top+1))
        assert Q(ell-7*K1, 6) >= top+1
        assert top+1-top-Q(1, 10) == Q(9, 10)
        count += 1
    print("PASS: two heat margins, engineering tops and graph powers", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_sources()
    check_powers()
