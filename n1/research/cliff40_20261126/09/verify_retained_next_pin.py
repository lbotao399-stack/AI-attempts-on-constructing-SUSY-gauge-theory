"""Exact finite algebra controls, not a physical conditional mixing proof."""
from fractions import Fraction as F
from random import Random

rng=Random(143208)
cases=0
for n in range(2,13):
    for _ in range(20):
        # Two source labels may contribute to the same degree-two monomial;
        # supports contain both coordinates. Keep complete coefficient l1.
        h=F(rng.randint(1,5),3)
        R=F(rng.randint(1,7))
        a=[[F(0) for j in range(n)] for i in range(n)]
        hit=[F(0) for i in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                for _ in range(2):
                    c=F(rng.randint(-5,5),9)
                    a[i][j]-=c
                    a[j][i]+=c
                    for k in (i,j):
                        hit[k]+=abs(c)*h*h*R
        C=max(hit)
        eps=C/(h*h*R)
        assert max(sum(map(abs,row)) for row in a)<=eps
        assert max(sum(abs(a[i][j]) for i in range(n)) for j in range(n))<=eps
        v=[F(rng.randint(-10,10),7) for i in range(n)]
        av=[sum(a[i][j]*v[j] for j in range(n)) for i in range(n)]
        assert sum(x*x for x in av)<=eps*eps*sum(x*x for x in v)
        # Unitary signed permutation left multiplication preserves norm.
        p=list(range(n))
        rng.shuffle(p)
        dv=[av[p[i]]*rng.choice((-1,1)) for i in range(n)]
        assert sum(x*x for x in dv)==sum(x*x for x in av)
        assert abs(sum(v[i]*dv[i] for i in range(n)))<=eps*sum(x*x for x in v)
        # Numerical-range gap after exact signed mass reserve.
        g=4*eps+1
        mcost=g/2
        actual=(g-mcost)*sum(x*x for x in v)+sum(v[i]*dv[i] for i in range(n))
        assert actual>=g/4*sum(x*x for x in v)
        cases+=1
# Negative control: non-skew row bound alone does not bound the Euclidean norm.
n=5
a=[[F(j==0) for j in range(n)] for _ in range(n)]
assert max(sum(row) for row in a)==1
assert sum(row[0]**2 for row in a)==n>1
print(f"PASS {cases} exact rooted quadratic and gap controls; non-skew negative control")
