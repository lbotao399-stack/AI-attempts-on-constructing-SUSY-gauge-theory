import sympy as S
from itertools import product
E=S.Matrix([[0,-1],[1,0]])
p=S.Matrix(2,2,S.symbols('p00 p01 p10 p11'))
L=E*p
U=L*E.T
w=S.symbols('w0:4')
def W(a,b,c):return w[a+b+c]
def C(b,d,a):return sum(W(a,b,r)*L[r,d] for r in range(2))
for a in range(2):
 assert S.expand(sum(U[b,d]*C(b,d,a) for b,d in product(range(2),repeat=2)))==0
for a,b,d in product(range(2),repeat=3):
 assert C(b,d,a)==C(a,d,b)
def curl(a,d,e):return S.expand(sum((L[b,d]*C(b,e,a)+L[b,e]*C(b,d,a))/2 for b in range(2)))
assert curl(0,1,1).subs(dict(zip(list(p)+list(w),[1,0,0,1,1,0,0,0])))==1
print("PASS exact 2x2 spin momentum transverse traceless current-W map, nonzero symmetric curl")

