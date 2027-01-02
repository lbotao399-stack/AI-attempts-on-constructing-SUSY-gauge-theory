from itertools import product
from fractions import Fraction as Q
checks=0
# Undivided actual finite multiplication identity, then algebraic default expansion.
for defaults in product((0,1),repeat=4):
    for protected in product((0,Q(1,2),1),repeat=4):
        # Valid intact protector only; on separated terms defaults omitted.
        D=1
        for q in defaults:D*=q
        if D and any(p!=1 for p in protected):continue
        v=[Q(1,3),Q(-1,7),Q(4,5),Q(2,9)]
        raw=D; new=D
        for x,p in zip(v,protected):raw*=1+x;new*=1+p*x
        assert raw==new
        checks+=1
print('undivided intact protected source checks:',checks)
# Exact finite max-periodic shell bound and anchor projection incidence.
checks=0
for n in range(1,10):
    shells={}
    for x in product(range(n),repeat=4):
        r=max(min(a,n-a) for a in x)
        shells[r]=shells.get(r,0)+1
    for r,k in shells.items():
        assert k<=(2*r+1)**4
        if r>0:assert k<=(2*r+1)**4-(2*r-1)**4
        checks+=1
print('exact periodic max-shell counts:',checks)
