"""Exact finite checks, not proof of universal seam transport."""
from itertools import product
count=0
for n in range(2,25,2):
    z=lambda x: (-1)**sum(t>n//2 for t in x)
    for x in product(range(n),repeat=4):
        for i in range(4):
            y=list(x);y[i]=(y[i]+1)%n
            assert (-1 if x[i]==n//2 else 1)==z(x)*(-1 if x[i]==n-1 else 1)*z(y)
            count+=1
        if all(a!=n//2 for a in x):
            r=[a if a<n//2 else a-n for a in x]
            assert z(x)==(-1)**sum(a<0 for a in r)
print("PASS",count,"even-period 4D directed seam links")
