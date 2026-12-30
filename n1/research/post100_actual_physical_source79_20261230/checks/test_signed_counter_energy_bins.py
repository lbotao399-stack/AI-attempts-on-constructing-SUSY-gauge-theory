"""Exact finite counter algebra for signed total charge and down-energy bins.

Uses a piecewise-linear lower-bin partition to test the algebra; the actual
smooth protected bin cap and source integration are not supplied by this test.
"""
from fractions import Fraction as Q
from collections import defaultdict
from random import Random
rng=Random(79083)
for trial in range(1200):
    n=rng.randrange(1,8);D=[rng.randrange(-4,5) for _ in range(n)]
    E=[Q(rng.randrange(0,300),10) for _ in range(n)]
    A=Q(9)
    if sum(D)!=0 and sum(E)<A:
        E[0]+=A-sum(E)
    step=Q(1,10)
    # Each bin shift lower than E and within 2 steps, using the exact
    # two lower bin partition. Sum of weights = 1.
    state={(0,0):Q(1)}
    for d,e in zip(D,E):
        k=e//step;u=e/step-k
        # Linear interpolant between j=k−1 and j=k: e bins both <=E.
        bins=[(k-1,1-u),(k,u)]
        assert sum(w for j,w in bins)==1
        assert all(j*step<=e and e-j*step<=2*step for j,w in bins)
        nxt=defaultdict(Q)
        for (q,j),v in state.items():
            for j0,w in bins:
                # 2**j0 substitutes exp(lambda*bin), exact positive rational.
                nxt[q+d,j+j0]+=v*w*Q(2)**j0
        state=nxt
    # Bounded *linear* terminal functional returns full exact signed sum.
    threshold=A-2*n*step
    result=sum(v*q*Q(2)**(-j) for (q,j),v in state.items() if j*step>=threshold)
    assert result==sum(D)
print("PASS 1,200 exact signed counter/energy-bin factorizations, including cancellation of nonzero local grades.")
print("No regular-marker smoothness, common-source bound, or graded extraction is tested.")
