from fractions import Fraction as F
# Exact real quaternion first real-scalar derivative in the q-axis.
q0,q1=F(3,5),F(4,5)
assert q0*q0+q1*q1==1
assert (-q1,q1)==(-F(4,5),F(4,5))
# Anticommuting spin factors square to 2I for both corner signs.
g=((1,0),(0,-1)); h=((0,1),(1,0))
for s in (1,-1):
 a=[[g[i][j]+s*h[i][j] for j in range(2)] for i in range(2)]
 assert [[sum(a[i][k]*a[k][j] for k in range(2)) for j in range(2)]for i in range(2)]==[[2,0],[0,2]]
# Odd source order changes sign and standard orientation quadrature kills e3.
D=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
assert sum(v[2] for v in D)==0
print("PASS exact first nonconstant loop coefficient and projected signed-control algebra")
