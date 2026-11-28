from fractions import Fraction as F
from itertools import product
states=tuple(product((-1,1),repeat=2))
def mix(u,V):
    p=F(3+u[1],4)
    noise=lambda t: F(3 if V==t else 1,4)
    assert noise(1)+noise(-1)==1
    return p*noise(u[1])+(1-p)*noise(-u[1])
for V in (-1,1):
    z=sum(mix(u,V)*(2+u[0]) for u in states)/4
    law={u:mix(u,V)*(2+u[0])/(4*z) for u in states}
    assert sum(law.values())==1 and all(v>0 for v in law.values())
    for x,y in states:
        assert mix((x,y),V)==mix((-x,y),V)
        if x==1: assert law[x,y]==3*law[-x,y]
print('2 fixed coarse values: all 4 fine atoms in support; gauge kernel invariant; body tilt changes orbit odds 3:1')
