from fractions import Fraction as F
from itertools import product

def matmul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def cross(a,b):
    return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def rot(q):
    t,x,y,z=q; u=[x,y,z]; d=sum(i*i for i in q)
    C=[[0,-z,y],[z,0,-x],[-y,x,0]]
    return [[F((t*t-x*x-y*y-z*z)*(i==j)+2*u[i]*u[j]+2*t*C[i][j],d) for j in range(3)] for i in range(3)]
checks=0
for q in product(range(-3,4),repeat=4):
    if q==(0,0,0,0): continue
    R=rot(q); A=[[R[i][j]-(i==j) for j in range(3)] for i in range(3)]
    c=cross([row[0] for row in A],[row[1] for row in A])
    _,x,y,z=q; d=sum(i*i for i in q)
    # Cof(R-I) = 4 u u^T / |q|^2 for u=(x,y,z), with axis normal to fixed plane.
    assert c==[F(4*u*z,d) for u in [x,y,z]]
    assert sum(i*i for i in c)==F(16*(x*x+y*y+z*z)*z*z,d*d)
    if z==0: assert c==[0,0,0]; checks+=1
    checks+=2
print(f'PASS: {checks} exact rational rotation/cofactor/axis-plane checks')
