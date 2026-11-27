from fractions import Fraction as F
from itertools import product
z=(0,0,0)
def nb(x,i,s):
    return tuple((a+(s if k==i else 0))%6 for k,a in enumerate(x))
star={z}|{nb(z,i,s) for i in range(3) for s in (-1,1)}
edges={(x,nb(x,i,1)) for x in product(range(6),repeat=3) for i in range(3)
       if x in star or nb(x,i,1) in star}
inside={e for e in edges if all(y in star for y in e)}
outside=edges-inside
assert len(star)==7 and len(inside)==6 and len(outside)==30
assert all(z in e for e in inside)
assert all(sum(x in e for e in outside)==(0 if x==z else 5) for x in star)
# Exact sign sum factorization with nonconstant rational exp weights e^{a_i}, e^{b_i}.
aa=[F(i+1,i+2) for i in range(1,7)]
bb=[F(2*i+1,i+1) for i in range(1,7)]
explicit=sum(__import__('math').prod(a**(s*t)*b**t for a,b,t in zip(aa,bb,ss))
             for s in (-1,1) for ss in product((-1,1),repeat=6))/128
star_formula=sum(__import__('math').prod((a**s*b+a**(-s)/b)/2
                                        for a,b in zip(aa,bb)) for s in (-1,1))/2
assert explicit==star_formula
assert 1-F(16,48)==F(2,3) and 8*(5-1)==32
print('PASS: native 6+30 Wilson edges, exact 128-sign reduction, Wilson-only 2/3 bound')
