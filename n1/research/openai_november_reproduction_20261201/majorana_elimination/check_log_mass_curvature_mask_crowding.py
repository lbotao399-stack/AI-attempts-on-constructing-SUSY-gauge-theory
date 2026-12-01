"""Exact finite checks: torus private-link geometry and conditional tower."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def add(x, k, n):
    return tuple((v + (i == k)) % n for i, v in enumerate(x))


def plaquette(x, n):
    return {(x, 0), (x, 1), (add(x, 0, n), 1), (add(x, 1, n), 0)}


def select(xs, n):
    s = set(xs)
    out = []
    while s:
        x = s.pop()
        out.append(x)
        s.discard(add(x, 1, n))
        y = tuple((v - (i == 1)) % n for i, v in enumerate(x))
        s.discard(y)
    return out


def geometry(xs, n):
    out = select(xs, n)
    assert 3 * len(out) >= len(xs)
    selected_edges = set((x, 0) for x in out)
    for x in out:
        assert plaquette(x, n) & selected_edges == {(x, 0)}


def tower(seed):
    # Fully dependent positive table, event i sees bits i and a spectator.
    rng = Random(seed)
    n = 5
    states = list(product(range(2), repeat=n+1))
    w = {u: rng.randint(1, 4096) for u in states}
    for k in range(1, n+1):
        cap = []
        for i in range(k):
            vals = []
            for u in states:
                v = u[:i] + (1-u[i],) + u[i+1:]
                vals.append(Q(w[u] if u[i]==u[-1] else w[v],w[u]+w[v]))
            cap.append(max(vals))
        upper = Q(1)
        for p in cap:
            upper *= p
        assert Q(sum(w[u] for u in states if all(u[i]==u[-1] for i in range(k))),
                 sum(w.values())) <= upper


def main():
    checks = 0
    for n in range(3, 11):
        xs = list(product(range(n), repeat=4))
        geometry(xs, n)
        checks += 1
        rng = Random(n)
        for i in range(20):
            geometry({x for x in xs if rng.randrange(5) < i % 5}, n)
            checks += 1
    for seed in range(30):
        tower(seed)
        checks += 5
    print(f"{checks} exact torus private-link and dependent conditional-tower checks passed")


if __name__ == '__main__':
    main()
