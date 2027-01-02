from fractions import Fraction as Q
from random import Random
R=Random(14171)
for N in range(1,6):
    I=[(x,spin,c) for x in range(N) for spin in range(2) for c in range(3)]
    D=[(b,i) for b in (False,True) for i in I]
    for origin in range(N):
        price={frozenset((a,b)):Q(R.randrange(100),13) for a in D for b in D if a!=b}
        def tariff(a,b): return (1+max(abs(a[1][0]-origin),abs(b[1][0]-origin)))**4 * Q(5,7)**2
        whole=sum(tariff(*mask)*v for mask,v in price.items())
        actual=sum(tariff((True,i),(False,j))*price[frozenset(((True,i),(False,j)))] for i in I for j in I)
        actual+=sum(Q(1,2)*tariff((b,i),(b,j))*price[frozenset(((b,i),(b,j)))] for i in I for j in I if i!=j for b in (False,True))
        assert whole==actual
        for b in (False,True):
            # output half tariff vs duplicate old mixed tariff, same true root
            for i in I:
                for j in I:
                    c=Q(R.randrange(100),17)
                    new=0 if i==j else Q(1,2)*tariff((b,i),(b,j))*c
                    old=Q(1,2)*tariff((True,i),(False,j))*c
                    assert 0<=new<=old
print('PASS: 15 complete physical input-mask tariff domains; exact combined price, all output diagonal/nonzero domination')
