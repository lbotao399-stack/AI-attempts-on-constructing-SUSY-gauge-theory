import sympy as s
from itertools import product
I=s.I
G=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
C=-G[3]*G[1]; Ci=C.inv()
p=s.symbols('p1:5'); p2=sum(x*x for x in p); ps=sum((x*g for x,g in zip(p,G)),s.zeros(4))
P={(m,n):(p2*G[m]*ps*G[n]-p2*p[n]*G[m]-p2*p[m]*G[n]+p[m]*p[n]*ps)*Ci for m,n in product(range(4),repeat=2)}
zero=lambda M:M.applyfunc(s.expand)==s.zeros(*M.shape)
for n in range(4): assert zero(sum((p[m]*P[m,n] for m in range(4)),s.zeros(4)))
for m in range(4): assert zero(sum((p[n]*P[m,n] for n in range(4)),s.zeros(4)))
for m,n in product(range(4),repeat=2):
 assert zero(P[m,n]-P[n,m].T)
 assert zero(P[m,n][:2,:2]); assert zero(P[m,n][2:,2:])
print('PASS polynomial P cubic, doubly transverse, graded momentum exchange, mixed chirality only.')
pe=dict(zip(p,[0,0,0,1]))
K=s.BlockMatrix([[P[m,n].subs(pe)[:2,2:] for n in range(3)] for m in range(3)]).as_explicit()
assert K.rank()==2
print('PASS transverse 6x6 plus-minus block rank 2, exactly spin1/2 channel (spin3/2 kernel).')
