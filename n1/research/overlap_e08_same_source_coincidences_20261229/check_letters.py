"""Compare a CAR word on several coincident blocks with its reduction."""
from collections import defaultdict
from itertools import product


def check(value):
    if not value:
        raise ValueError("CAR test failed")


def act(word, occupied):
    sign = 1
    for letter in reversed(word):
        i, dual = divmod(letter, 2)
        bit = 1 << i
        if bool(occupied & bit) != bool(dual):
            return None
        if (occupied & (bit - 1)).bit_count() & 1:
            sign = -sign
        occupied ^= bit
    return occupied, sign


def action(word, n):
    return tuple(act(word, i) for i in range(1 << n))


def reduced(word, n):
    # Move equal coordinates together only after forming the ordered list.
    rows = [[] for _ in range(n)]
    s = 1
    for x in word:
        i = x // 2
        if sum(len(q) for q in rows[i + 1:]) % 2:
            s = -s
        row = rows[i]
        if row and row[-1] == x:
            return ()
        row.append(x)
        if len(row) == 3:
            check(row[0] == row[2])
            del row[1:]
    options = [((), s)]
    for i, row in enumerate(rows):
        if row == [2 * i, 2 * i + 1]:
            # X Y = 1 - Y X.
            options += [(w + tuple(reversed(row)), -z) for w, z in options]
        else:
            options = [(w + tuple(row), z) for w, z in options]
    return options


def proof(n, length):
    total = vanished = contacts = bad = 0
    for m in range(length + 1):
        for word in product(range(2 * n), repeat=m):
            expected = action(word, n)
            opts = reduced(word, n)
            check(len(opts) <= 2 ** min(m, n))
            for i, out in enumerate(expected):
                values = defaultdict(int)
                for term, s in opts:
                    result = act(term, i)
                    if result:
                        k, z = result
                        values[k] += s * z
                check({k: z for k, z in values.items() if z} ==
                      ({} if out is None else {out[0]: out[1]}))
            total += 1
            vanished += all(v is None for v in expected)
            contacts += len(opts) > 1
            if len(word) >= 2:
                # Deliberately move a left-side adjoint across a centered
                # slot of the next block as if they had different sites.
                i = len(word) // 2
                if word[i - 1] == (word[i] ^ 1):
                    wrong = list(word)
                    wrong[i - 1], wrong[i] = wrong[i], wrong[i - 1]
                    actual = tuple(None if t is None else (t[0], -t[1])
                                   for t in action(wrong, n))
                    bad += actual != expected
    check(min(contacts, bad) > 0)
    return total, vanished, contacts, bad


if __name__ == "__main__":
    print("PASS", "ordered words, zero, expanded, caught interblock errors",
          *[sum(v) for v in zip(proof(2, 7), proof(3, 6))])
