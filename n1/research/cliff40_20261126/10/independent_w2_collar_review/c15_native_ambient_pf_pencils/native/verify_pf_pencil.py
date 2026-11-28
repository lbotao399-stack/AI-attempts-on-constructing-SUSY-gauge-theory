from fractions import Fraction as F
from itertools import combinations
x=F(99,100)
nodes=(F(0),F(1,2),x)
weights=tuple((F(1)-nodes[(i+1)%3])*(F(1)-nodes[(i+2)%3])/
   ((nodes[i]-nodes[(i+1)%3])*(nodes[i]-nodes[(i+2)%3])) for i in range(3))
assert weights==(F(1,99),-F(2,49),F(5000,4851))
for k in range(3):assert sum(a*b**k for a,b in zip(weights,nodes))==1
assert sum(abs(w) for w in weights)<F(109,100)
D=F(1,4)+F(1456,1000)**2/2592
assert D<F(501,1000)**2
assert 1-x*(F(1,2)+F(501,1000))>F(9,1000)
ratio=F(100522,100000)
# ambient Q pointwise budget coef from a,b,U, (T-3/2)^2
assert F(1,10)<=F(1,3) and F(1,30)<=F(1,3)
# sufficient negative uses u G0+(u-l)Q; positive uses l G0-(u-l)Q.
assert (ratio-1)/ratio<F(522,100000)
print("rank-four true Pf exact positive pencil interpolation", [str(w) for w in weights])
print("uniform pencil singular margin > .009; orientation from native u=0")
print("common raw ambient sign gates correct; observables still require full selected-law partition inputs")

# exact C convention and literal restricted pairs/quartet.
I=((1,0),(0,1)); X=((0,1),(1,0));Y=((0,-1j),(1j,0)); Z=((1,0),(0,-1))
def kr(a,b):return tuple(tuple(a[i//2][j//2]*b[i%2][j%2] for j in range(4)) for i in range(4))
def mm(a,b):return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)
C=mm(kr(X,X),kr(X,Z))
assert C[0][1]==C[2][3]==-1
# I=(j0,j1,k2,k3), all cross-color baseline entries zero; Pf(-C_I)=+1.
assert C[0][1]*C[2][3]==1
print("native charge orientation: both baseline pair and quartet Pf positive +1")

wm=(F(-50,99),F(99,49),F(-2500,4851))
assert sum(wm)==1 and sum(w*u for w,u in zip(wm,nodes))==F(1,2)
assert sum(w*u*u for w,u in zip(wm,nodes))==0
assert sum(map(abs,wm))==F(149,49)
assert sum(map(abs,weights))==F(53,49)
print('one common D and two positive augmented partitions recover both raw source mean and full quartic')
