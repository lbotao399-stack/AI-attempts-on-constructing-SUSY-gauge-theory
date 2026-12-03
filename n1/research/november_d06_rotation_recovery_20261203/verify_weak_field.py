"""Free-group tree words and exact cutoff powers used in (W4)--(W6)."""

from fractions import Fraction
from itertools import product


def inverse(word):
    return [(x, mu, -sign) for x, mu, sign in reversed(word)]


def reduced(word):
    stack = []
    for x, mu, sign in word:
        if stack and stack[-1] == (x, mu, -sign):
            stack.pop()
        else:
            stack.append((x, mu, sign))
    return stack


def path(directions):
    vertex = [0] * 4
    edges = []
    for mu in directions:
        edges.append((tuple(vertex), mu, 1))
        vertex[mu] += 1
    return edges


def tree_checks():
    extent = 3
    edge_count = 0
    interchanges = 0
    for x in product(range(extent + 1), repeat=4):
        ordered = [mu for mu in range(4) for _ in range(x[mu])]
        for mu, coordinate in enumerate(x):
            if coordinate == extent:
                continue
            edge_count += 1
            word = ordered + [mu]
            start = path(word)
            factors = []
            cursor = len(word) - 1
            count = 0
            while cursor and word[cursor - 1] > mu:
                old = path(word)
                word[cursor - 1], word[cursor] = word[cursor], word[cursor - 1]
                new = path(word)
                prefix = old[:cursor - 1]
                face = old[cursor - 1:cursor + 1] + inverse(new[cursor - 1:cursor + 1])
                assert reduced(old + inverse(new)) == reduced(prefix + face + inverse(prefix))
                factors.extend(prefix + face + inverse(prefix))
                cursor -= 1
                count += 1
            assert word == sorted(word)
            assert count == sum(x[mu + 1:]) <= 3 * extent
            assert reduced(factors) == reduced(start + inverse(path(word)))
            interchanges += count
    print(f"Verified {edge_count} ordered-tree edges and {interchanges} exact free-group face swaps.")


def probability_checks():
    # For n>=2, m in [n^(-3/2),1]. Use pi<4, sqrt(6)<3.
    assert 24 * 1536**3 <= 2**37
    link_prefactor_power = 72 + 37
    pfaffian_prefactor_power = 5  # 9 n^(3/2) <= n^5
    assert 9**2 <= 2**7
    prefactor = 4 * link_prefactor_power + 6 * pfaffian_prefactor_power
    assert prefactor == 466
    # log n <= n. V=(8n^2)^4 and beta*delta^2=n^12.
    assert 8 * prefactor * 8**4 <= 256**3
    print("For n>=256 and n^(-3/2)<=m<=1, the exact entropy budget gives p_n<=exp(-n^12/4).")


def physical_power_checks():
    for inverse_mass_exponent, expected_gauge, expected_tail in (
            (1, -5, 12), (Fraction(3, 2), -3, Fraction(27, 2))):
        # n^9 * (96 n^2 delta / m^2) / m^2, delta=n^-20.
        assert 9 + 2 - 20 + 4 * inverse_mass_exponent == expected_gauge
        assert 9 + 3 * inverse_mass_exponent == expected_tail
    print("Physical source powers verified for fixed M and for the massless sequence.")


if __name__ == "__main__":
    tree_checks()
    probability_checks()
    physical_power_checks()
