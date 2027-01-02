"""Translation on a finite supercommutative source ring and a null spectator."""
from fractions import Fraction as Q
from itertools import permutations


def plus(*args):
    out = {}
    for a in args:
        for k, v in a.items():
            out[k] = out.get(k, 0)+v
    return {k: v for k, v in out.items() if v}


def scale(x, a):
    return {k: x*v for k, v in a.items() if x*v}


def times(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            if not set(i).isdisjoint(j):
                continue
            k = tuple(sorted(i+j))
            sign = (-1)**sum(u > v for u in i for v in j)
            out[k] = out.get(k, 0) + sign*x*y
    return plus(out)


def exp(a):
    assert () not in a
    out = term = {(): Q(1)}
    for k in range(1, 5):
        term = scale(Q(1, k), times(a, term))
        out = plus(out, term)
    assert not times(a, term)
    return out


def log(a):
    assert a.get(()) == 1
    x = plus(a, {(): -1})
    out, term = {}, {(): 1}
    for k in range(1, 5):
        term = times(x, term)
        out = plus(out, scale(Q((-1)**(k-1), k), term))
    assert not times(x, term)
    return out


def mean(seq):
    return scale(Q(1, len(seq)), plus(*seq))


def tests():
    # Eight odd labels, with two independent halves.
    ns = {(): 1, (0, 5): 1, (1, 3, 4, 7): -5, (2, 6): 7,
          (0, 1, 2, 3, 4, 5, 6, 7): -2}
    spectator = {(0, 1): 5, (3, 7): -2, (2, 4, 5, 6): 3}
    samples = 0
    for order in permutations(range(4)):
        a, b, c, d = order
        halves = []
        for t in range(3):
            x = {tuple(sorted((a, b))): Q(t+2, 3),
                 tuple(sorted((a, c))): Q(2-t, 5),
                 tuple(sorted((c, d))): t*t+1, (0, 1, 2, 3): -t}
            y = {tuple(7-i for i in k[::-1]): (-1)**(len(k)//2)*v
                 for k, v in x.items()}
            halves.append((x, y))
        sub = [plus(x, y) for x, y in halves]
        values = [times(exp(scale(-1, s)), ns) for s in sub]
        avglog = mean(list(map(log, values)))
        target = times(exp(scale(-1, mean(sub))), ns)
        assert target == exp(avglog)
        for k, value in enumerate(values):
            dlog = plus(avglog, scale(-1, log(value)))
            assert dlog == plus(sub[k], scale(-1, mean(sub)))
            assert times(exp(dlog), value) == target
            assert times(exp(dlog), times(exp(scale(-1, sub[k])), spectator)) == times(
                exp(scale(-1, mean(sub))), spectator)
            l, r = (plus(halves[k][j], scale(-1, mean([s[j] for s in halves])))
                    for j in range(2))
            assert times(exp(l), exp(r)) == exp(dlog)
            samples += 1
    return samples


if __name__ == "__main__":
    print(f"{tests()} connected translation, null spectator and disjoint-half identities")
