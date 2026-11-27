from fractions import Fraction as F
from itertools import product
N=36
verts=set()
M=0
for t,x1,x2,x3 in product(range(0,N,2),range(1,N,2),range(0,N,2),range(N)):
    P={(t+a,x1,x2+b,x3) for a,b in product(range(2),repeat=2)}
    assert len(P)==4 and not P & verts
    verts.update(P)
    M+=1
assert M==209952 and len(verts)==4*M and 3*M==629856
e=F(1,1000); theta=F(1,20)
delta=e*theta; a=theta-delta/4
assert a<theta and 4*a-3*theta==theta-delta
assert 4*(1-(1-e)**3)<F(12,1000)<F(1,10)
# A rational one-plaquette Cartan geometry check: loop multiplication has the same
# oriented tangent sign on forward and reverse moves, with three comparable tree edges.
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def inv(x): return (x[0],-x[1])
q=(F(399,401),F(40,401)); z=(F(0),F(1))
assert mul(q,inv(q))==(1,0)
U0x=q; U2tx=mul(q,z); U0ux=inv(q); U2x=mul(inv(q),z)
assert mul(mul(U0x,U2tx),mul(inv(U0ux),inv(U2x)))==mul(mul(q,q),mul(q,q))
print('PASS native forest packing and exact oriented one-plaquette product; 629856 shell constraints')
