"""Exact auxiliary controls, not actual conditional sampling."""
from fractions import Fraction as Q
from math import factorial
# Formal log via G'=G L': exact constant source coefficients.
def log_coeff(g):
    l=[Q(0)]
    for n in range(1,len(g)):
        l.append((n*g[n]-sum(k*l[k]*g[n-k] for k in range(1,n)))/n)
    return l
for c in [Q(-3,2),Q(0),Q(5,3)]:
    g=[c**n/factorial(n) for n in range(11)]
    l=log_coeff(g)
    assert l[1]==c and all(x==0 for x in l[2:])
g=[Q(1,factorial(n)) if n%2==0 else Q(0) for n in range(11)]
l=log_coeff(g)
assert l[2]==Q(1,2) and l[4]==Q(-1,12) and l[6]==Q(1,45)
# Conditional variance controls: reference moments E O=0, E O²=1/4.
checks=0
for a in [Q(1,10),Q(1,2),Q(1)]:
    for b in [Q(-1),Q(-1,3),Q(0),Q(2,3),Q(1)]:
        mean=(1-a)*b
        second=a/4+(1-a)*b*b
        var=second-mean*mean
        assert var>=a/4
        for c in [Q(-2),Q(-1),Q(0),Q(2,5),Q(1)]:
            ex=second-2*c*mean+c*c
            assert ex>=a*(Q(1,4)+c*c)
            checks+=1
print(f"PASS: constant and cosh formal logs; {checks} exact variance controls")
