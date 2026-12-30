from itertools import product
def inv(w): return [(x,-s) for x,s in reversed(w)]
def reduce(w):
    out=[]
    for x,s in w:
        if out and out[-1]==(x,-s): out.pop()
        else: out.append((x,s))
    return out
def a(i,j): return [(('x',i,j),1)]
def b(i,j): return [(('y',i,j),1)]
def p(i,j): return a(i,j)+b(i+1,j)+inv(a(i,j+1))+inv(b(i,j))
def conj(u,w): return u+w+inv(u)
fine=conj(a(0,0),p(1,0))+p(0,0)+conj(b(0,0)+a(0,1),p(1,1))+conj(b(0,0),p(0,1))
coarse=a(0,0)+a(1,0)+b(2,0)+b(2,1)+inv(a(1,2))+inv(a(0,2))+inv(b(0,1))+inv(b(0,0))
assert reduce(fine)==coarse
# Verify quaternion second-order vector polynomial coefficients for 4 arbitrary q_i at identity.
import sympy as s
n=4; t=s.Symbol('t')
xs=[s.Matrix([s.Symbol(f'x{i}_{j}') for j in range(3)]) for i in range(n)]
def poly2(z): return s.expand(z).as_poly(t).truncate(3) if False else s.Add(*(s.expand(z).coeff(t,i)*t**i for i in range(3)))
def mul(q,r):
    a,x=q; b,y=r
    return poly2(a*b-x.dot(y)),(a*y+b*x+x.cross(y)).applyfunc(poly2)
q=(s.Integer(1),s.zeros(3,1))
for x in xs: q=mul(q,(1-t*t*x.dot(x)/2,t*x))
expected=sum(xs,s.zeros(3,1))*t+sum((xs[i].cross(xs[j]) for i in range(n) for j in range(i+1,n)),s.zeros(3,1))*t*t
assert all(s.expand(u-v)==0 for u,v in zip(q[1],expected))
# Color-diagonal contraction with epsilon is identically zero.
from itertools import product
assert all(sum(s.LeviCivita(a,b,c)*int(a==b) for a,b in product(range(3),repeat=2))==0 for c in range(3))
print('PASS exact 2x2 boundary word; four-quaternion degree-2 vector expansion; flat-color contraction.')
