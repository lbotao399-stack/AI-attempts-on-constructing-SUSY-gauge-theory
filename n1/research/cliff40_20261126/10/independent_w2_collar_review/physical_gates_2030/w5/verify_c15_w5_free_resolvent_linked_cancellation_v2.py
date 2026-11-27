from fractions import Fraction as F
def T(a):return tuple(zip(*a))
def mul(a,b):return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in T(b)) for r in a)
def diag(*a):return tuple(tuple(x if i==j else 0 for j in range(len(a))) for i,x in enumerate(a))
I=diag(1,1,1)
x,y=F(3,5),F(4,5);c=x*x-y*y;s=2*x*y
R=((1,0,0),(0,c,s),(0,-s,c))
assert mul(R,T(R))==I
M=tuple(tuple(F(a+b)/2 for a,b in zip(w,z)) for w,z in zip(I,R))
assert mul(M,T(M))==diag(1,F(9,25),F(9,25))
assert 3-sum(mul(M,T(M))[i][i] for i in range(3))==F(32,25)
# Exact finite subgroup average agrees with SO(3) first-moment annihilation
# (identity plus half-turns, all valid adjoint gauge values).
h=(I,diag(1,-1,-1),diag(-1,1,-1),diag(-1,-1,1))
assert all(sum(g[i][j] for g in h)==0 for i in range(3) for j in range(3))
# Rotation-invariant Gram pairing survives that very same average.
assert all(mul(mul(M,T(g)),mul(g,T(M)))==mul(M,T(M)) for g in h)
print("actual two shortest paths Gram loss 32/25; open center-fixing projection distinguishes cancellation")
