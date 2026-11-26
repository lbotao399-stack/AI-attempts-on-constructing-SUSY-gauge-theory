"""Checks the exact residue/connected rectangle cover formulas in the source geometry."""
from itertools import product
from math import prod

def interval_centers(x,L,lo,hi):
    return [c for c in range(-100,101) if lo<=x-L*c<=hi]
def per_root(L,J,x):
    r=(J+3)*L
    return sum(prod(len(interval_centers(x[i],L,-r,r+(L if i==mu else 0)))
                    for i in range(4)) for mu in range(4))
for L,J in [(1,0),(2,1),(3,0),(3,2)]:
    a=J+3
    ct=max(per_root(L,J,x) for x in product(range(L),repeat=4))
    assert ct==per_root(L,J,(0,)*4)==4*(2*a+2)*(2*a+1)**3
    r=a*L; m=2*r+1; M=m+L
    for B in (0,1,r,r+1,r+2):
        def centers(n):
            return list(range(B,n-B)) if n>2*B else [(n-1)//2]
        axes=[centers(M)]+[centers(m)]*3
        assert prod(map(len,axes))==max(M-2*B,1)*max(m-2*B,1)**3
        assert all(all(min(abs(x-c) for c in C)<=B for x in range(n))
                   for n,C in zip([M]+[m]*3,axes))
print("verified original r=(J+3)L rectangle root counts and Chebyshev erosion covers")
print("J=0,L=3: site-hit envelope",per_root(3,0,(0,)*4),"cover envelopes at B=0,9,10,11: 150898,4,2,1")
assert (2*9+3+1)*(2*9+1)**3==150898
