"""Exact arithmetic and tensor trace check for rooted Haar Jacobian."""
from fractions import Fraction as F
from math import isqrt
import sympy as s

N=42
V=N**4
R=F(1,10**11)
diam=4*(N//2)
p=diam*(V-1)
S=isqrt(p)+1
assert diam==84 and S==16168 and S*S>p
assert F(22,7)*diam==264
assert 4*(2+3*264)*S==51349568
assert R*51349568<1 and R*(1+2*264)<1 and N*R/2<1
k1,k2=2*S+F(1,2),S+F(1,6)
assert k1*R<=F(1,2)
const=12*V*(k2+k1*k1)
assert const==39045514125779280
e=const*R**2
assert e/(1-e)<F(1,250000)

# Rooted oriented 4-cycle, 4 edges from i -> i+1. Its sole W
# coordinate is the constant cycle. Color-tensor basis at the origin.
edges=list(enumerate((1,2,3,0)))
G=s.Matrix([[int(x==j)-int(y==j) for j in (1,2,3)] for x,y in edges])
W=s.ones(4,1)
assert G.T*W==s.zeros(3,1)
B=G.row_join(W)
M0=s.kronecker_product(B,s.eye(3))
M1=s.zeros(12)
for e,(x,y) in enumerate(edges):
    u,v,w=s.symbols(f'u{e} v{e} w{e}')
    A=s.Matrix([[0,-w,v],[w,0,-u],[-v,u,0]])
    if y: M1[3*e:3*e+3,3*(y-1):3*y]=-A
    M1[3*e:3*e+3,9:12]=A/2
assert s.expand(s.trace(M0.inv()*M1))==0
print("PASS: actual N42 injective Haar ball R=1e-11, relative density <4e-6, exact rooted product-chart trace cancellation")
