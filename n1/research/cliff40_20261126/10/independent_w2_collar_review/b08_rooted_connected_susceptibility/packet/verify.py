from fractions import Fraction as F
from itertools import product

V=16
e=F(1,4)
def slope(spins):
    n=0
    sx=ss=sxs=0
    for x in spins:
        n+=1
        s=sum(x)
        sx+=x[0];ss+=s;sxs+=x[0]*s
    return 1-e*e*(F(sxs,n)-F(sx,n)*F(ss,n))
a=slope(product((-1,1),repeat=V))
b=slope([(t,)*V for t in (-1,1)])
c=slope([(t,)*(V+1) for t in (-1,1)])
assert (a,b,c)==(F(15,16),0,F(-1,16))
print(f'V={V} epsilon={e}: independent={a}, common={b}; common V={V+1}: {c}')
