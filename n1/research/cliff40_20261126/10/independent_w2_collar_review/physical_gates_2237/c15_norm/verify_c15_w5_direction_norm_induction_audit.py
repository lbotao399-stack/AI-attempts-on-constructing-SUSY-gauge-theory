from fractions import Fraction as F
# Exact SO(3) lifts of I and i sigma1, reflection mask, and flat color-curl probe.
R=(1,-1,-1)
g=(0,0,1,1)
U=[g[i]^g[(i+1)%4] for i in range(4)]
theta=F(1,7)
L=[theta*(R[1] if e else 1) for e in U]
assert L==[theta,-theta,theta,-theta]
assert all(abs(L[i]-L[(i+1)%4])==2*theta for i in range(4))
def phi(i,j):return i*j
def A(i,j,a):return theta*(phi(i+(a==0),j+(a==1))-phi(i,j))
def curl(f,i,j):return f(i,j,0)+f(i+1,j,1)-f(i,j+1,0)-f(i,j,1)
assert curl(A,0,0)==0
mask=lambda i,j,a:A(i,j,a) if a==1 else F(0)
assert curl(mask,0,0)==theta
# Affine curl is equal on disjoint translates; actual allowed spike breaks it.
def bilinear_diff(A,B):
    return curl(A,0,0)*curl(B,0,0)-curl(A,0,2)*curl(B,0,2)
def affine(i,j,a):return theta*((1+3*i+2*j) if a==0 else (4-i+5*j))
assert bilinear_diff(affine,affine)==0
spike=lambda i,j,a:theta if (i,j,a)==(0,0,0) else F(0)
assert bilinear_diff(spike,spike)==theta**2
print("actual flat right-to-left roughness, masked gradient noncurl loss, affine Hessian blind spike verified exactly")
