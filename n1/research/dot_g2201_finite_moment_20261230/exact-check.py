from fractions import Fraction as F
from itertools import product
from math import prod
# Exact 2-mode CAR transition counterexample, not a physics simulation.
M=((F(1),F(4,5)),(F(0),F(0)))
I=((F(1),F(0)),(F(0),F(1)))
xs=((F(1),F(1,2)),(F(3,10),F(1)))
ys=((F(1),F(1,5)),(F(2,5),F(9,10)))
def pair(y,m,x): return sum(y[i]*m[i][j]*x[j] for i in range(2) for j in range(2))
A=[[pair(y,M,x) for x in xs] for y in ys]
C=[[pair(y,I,x) for x in xs] for y in ys]
B=[[C[i][j]-A[i][j] for j in range(2)] for i in range(2)]
det=lambda m:m[0][0]*m[1][1]-m[0][1]*m[1][0]
K=[[B[0][0],B[0][1]],[-A[1][0],B[1][1]]]
assert det(K)==F(-51,100) and det(A)==0 and det(K)-det(B)==B[0][1]*C[1][0]
print('A=',A,'B=',B,'C=',C,'ordered=',det(K),'naive_A=',det(A),'all_B=',det(B))
# Direct Fock-state action, independent of determinant formula.
def act(v, coefficients, create):
    out=[F(0)]*4
    for state,w in enumerate(v):
        for mode,c in enumerate(coefficients):
            occupied=bool(state & (1<<mode))
            if create == occupied: continue
            sign=(-1)**((state & ((1<<mode)-1)).bit_count())
            out[state^(1<<mode)] += w*c*sign
    return out
v=[F(0),F(1),F(0),F(0)]
for coeff,create in [(xs[1],True),(ys[1],False),(xs[0],True),(ys[0],False)]:
    v=act(v,coeff,create)
direct=v[1]+F(4,5)*v[2]
assert direct==det(K)==F(-51,100)
print('direct Fock action=',direct)

# Exact mixture over four hidden-history components, each with independent
# last-output block flags and two complementary observations. Enumerate all
# flags. Posterior mixture weights vary with observed complement; no unconditional
# independence is assumed. Fraction arithmetic, not a lattice gauge simulation.
hist=[F(1,10),F(2,10),F(3,10),F(4,10)]
q=F(1,5); n=6
rates=[[q+F((3*j+2*h)%7,10) for j in range(n+2)] for h in range(len(hist))]
assert all(q<=p<=1 for row in rates for p in row)
checks=0
for ext in product((0,1), repeat=2):
    w=[hist[h]*prod(rates[h][n+j] if ext[j] else 1-rates[h][n+j] for j in range(2)) for h in range(len(hist))]
    Z=sum(w); assert Z>0
    mass=[F(0)]*(n+1)
    for flags in product((0,1),repeat=n):
        p=sum(w[h]*prod(rates[h][j] if flags[j] else 1-rates[h][j] for j in range(n)) for h in range(len(hist)))/Z
        mass[sum(flags)]+=p
    assert sum(mass)==1
    for z in [F(0),F(1,4),F(1,2),F(3,4),F(1)]:
        assert sum(p*z**j for j,p in enumerate(mass)) <= (1-q+q*z)**n; checks+=1
    assert mass[0] <= (1-q)**n; checks+=1
print('conditional exact-rational mixture checks:',checks,'all pass; synthetic finite sanity check only')
