"""Finite exact controls for the conditional tile bound, not physical SU(2)."""
from fractions import Fraction as Q
from itertools import product, combinations


def weight(config, d, c):
    # Nonindependent positive law. The two factors model local bulk rarity
    # and interactions with adjacent observed/unobserved tile coordinates.
    return d ** sum(config) * c ** sum(config[i] == config[(i + 1) % len(config)]
                                      for i in range(len(config)))


nratio = nseq = nweighted = nroot = 0
for n in range(3, 7):
    configs = list(product((0, 1), repeat=n))
    for d, c in product((Q(1, 7), Q(1, 9), Q(1, 13)), (Q(1), Q(2), Q(3, 2))):
        w = {x: weight(x, d, c) for x in configs}
        Z = sum(w.values())
        # Max odds against the entire held exterior: two ring edges.
        p = d*c**2/(1+d*c**2)
        for i in range(n):
            for x in configs:
                if x[i] != 0:
                    continue
                y = x[:i]+(1,)+x[i+1:]
                assert w[y]/(w[x]+w[y]) <= p
                nratio += 1
        for k in range(1, n+1):
            for S in combinations(range(n), k):
                T = sum(w[x] for x in configs if all(x[i] for i in S))
                assert T/Z <= p**k
                nseq += 1
                # A nonconstant bounded nonnegative payload on the actual
                # same law; q represents exp(C_src per tile).
                q = Q(4, 3)
                W = sum(w[x]*(q**sum(x[i] for i in S))/(1+sum(x))
                        for x in configs if all(x[i] for i in S))
                assert W/Z <= (p*q)**k
                nweighted += 1

# Rooted animal count and exact weighted component expectation on finite torus.
for n in range(3, 9):
    configs = list(product((0, 1), repeat=n))
    def comp(x):
        if not x[0]: return frozenset()
        s, todo = {0}, [0]
        while todo:
            i = todo.pop()
            for j in ((i-1)%n, (i+1)%n):
                if x[j] and j not in s:
                    s.add(j); todo.append(j)
        return frozenset(s)
    Csets = {comp(x) for x in configs} - {frozenset()}
    for k in range(1, n+1):
        assert sum(len(C)==k for C in Csets) <= 2**(2*(k-1))
        nroot += 1
    d,c,q = Q(1, 50),Q(2),Q(4,3)
    w = {x: weight(x,d,c) for x in configs}; Z=sum(w.values())
    p = d*c*c/(1+d*c*c)
    a = 4*p*q; assert a < 1
    for m in range(1,n+1):
        actual = sum(w[x]*q**len(comp(x)) for x in configs if len(comp(x))>=m)/Z
        assert actual <= a**m/(4*(1-a))
        nroot += 1

# Negative: tiny globally normalized unnormalized weighted mass gives no
# upper bound on the fixed-V normalized connected source coefficient.
p=Q(1,10**12); B=Q(10**4)
assert p*B < Q(1,1000) and (p*B)/p == B
# Negative: thickening a one-dimensional rough tube to a four-dimensional
# box worsens the ratio of the paid crossing cap to its available gap.
for ell in (10,100,1000):
    g,C=Q(1,100),Q(1)
    assert C*ell**3 > g*ell
print(f'PASS conditional ratios {nratio}, sequential intersections {nseq}, weighted {nweighted}, rooted {nroot}; 2 negative controls')

# Distinct witnesses can overlap; independent product law still pays each
# distinct witness once. Four adjacent labels per face on a cyclic toy graph.
nwitness = 0
for n in range(4, 9):
    p = Q(1, 13)
    noise = list(product((0,1), repeat=n))
    for k in range(1,n+1):
        for S in combinations(range(n), k):
            choices = [[(i+j)%n for j in range(4)] for i in S]
            exact_event = sum(p**sum(x)*(1-p)**(n-sum(x))
                              for x in noise if all(any(x[j] for j in C) for C in choices))
            assignment_union = sum(p**len(set(A)) for A in product(*choices))
            assert exact_event <= assignment_union <= 4**k*p**((k+3)//4)
            nwitness += 1
    # independent full payload moment equals product, without changing denominator
    W = {x: Q(1+sum(x), 1+2*sum(x)) for x in noise}
    E = sum(W.values()) / len(noise)
    event = sum(p**sum(x)*(1-p)**(n-sum(x)) for x in noise if x[0])
    joint = sum(w*p**sum(g)*(1-p)**(n-sum(g))/len(noise)
                for x,w in W.items() for g in noise if g[0])
    assert joint == E*event
print(f'PASS overlapping independent noise witness assignments {nwitness}; exact product payload checks 5')
