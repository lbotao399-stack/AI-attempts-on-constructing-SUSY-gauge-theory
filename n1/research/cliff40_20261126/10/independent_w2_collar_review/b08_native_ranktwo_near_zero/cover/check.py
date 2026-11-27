import json
from fractions import Fraction as F
from itertools import product
rows=[]
for n in [2,6,10]:
    m=n//2
    assert m%2==1
    def o(x):return (-1)**(x[0]//2)
    def add(x,j):return tuple((t+(i==j))%n for i,t in enumerate(x))
    total=0
    for x in product(range(n),repeat=4):
        for d in range(4):
            y=add(x,d)
            s=-1 if d==0 and x[0]==n-1 else 1
            s2=-1 if d==0 and x[0]%2==1 else 1
            assert o(x)*s*o(y)==s2
            assert all(y[i]%2==(x[i]+(i==d))%2 for i in range(4))
            total+=1
    assert m**4*F(1,m**2)**2==1
    rows.append({"N":n,"cells":m**4,"links_verified":total})
print(json.dumps(rows,indent=2))
