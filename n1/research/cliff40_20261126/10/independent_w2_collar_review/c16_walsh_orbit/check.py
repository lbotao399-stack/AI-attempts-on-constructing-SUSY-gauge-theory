import json
from fractions import Fraction as F
from itertools import product

def sign(k,j):
    return (-1)**(bin(k&j).count("1"))
def fwht(rows):
    s=list(rows)
    size=1
    while size<8:
        for z in range(0,8,2*size):
            for j in range(z,z+size):
                a,b=s[j],s[j+size]
                s[j],s[j+size]=a+b,a-b
        size*=2
    return s
a=[5,2,-1,0,3,1,-2,4]
l=fwht(a)
assert l==[12,-2,10,12,0,6,6,-4]
assert fwht(l)==[8*t for t in a]
for k,g in product(range(8),repeat=2):
    assert sum(a[g^h]*sign(k,h) for h in range(8))==l[k]*sign(k,g)
# Independent conditional bond bits after frame fix. This verifies the algebra
# identity, NOT original samples nor independence after integrating frame tags.
rows=[[F((-1)**(j&1),2)+F(j,16),F((-1)**j,3)+F(j,16)] for j in range(8)]
mu=[sum(x)/2 for x in rows]
variance=sum((x[0]-x[1])**2/4 for x in rows)
all_sums=[0]*8
for v in product(range(2),repeat=8):
    w=fwht(rows[j][v[j]] for j in range(8))
    for k,x in enumerate(w):
        all_sums[k]+=x*x/256
assert all(x==variance+y*y for x,y in zip(all_sums,fwht(mu)))
print(json.dumps({"eigenvalues":l,"all_exact_conditionals":8,"global_dry_run":False},indent=2))
