"""Certificate for a single bare W2 collar block, at identity links, m=0."""
from fractions import Fraction as F
from math import isqrt
import numpy as np
from scipy.sparse.linalg import LinearOperator, bicgstab

n,D=9,10**12
shape=(n,)*4+(4,)
whole=(3,)*8+(4,)
even=(1,3,5,7)
x=(4,4,4,4)
p=np.array([[0,1],[1,0]],complex)
q=np.array([[0,-1j],[1j,0]],complex)
r=np.diag([1,-1])
gam=[np.kron(p,p), np.kron(p,q), np.kron(p,r), np.kron(q,np.eye(2))]
I=np.eye(4)
P={(mu,s):(I-s*g)/2 for mu,g in enumerate(gam) for s in (-1,1)}
hops=[]
for (mu,s), proj in P.items():
    a=[slice(None)]*4; b=a[:]
    a[mu],b[mu]=(slice(1,None),slice(0,-1)) if s>0 else (slice(0,-1),slice(1,None))
    hops.append((tuple(a),tuple(b),proj.T))

def cell_sum(v):
    return np.broadcast_to(v.reshape(whole).sum(axis=even,keepdims=True),whole).reshape(shape)

def mv(v):
    u=v.reshape(shape)
    y=4*u+cell_sum(u)/81
    for a,b,m in hops:
        y[a]-=u[b]@m
    return y.ravel()

op=LinearOperator((np.prod(shape),)*2,matvec=mv,dtype=complex)
rhs=np.zeros(shape,complex)
rhs[x+(0,)]=1
v,info=bicgstab(op,rhs.ravel(),rtol=2e-11,maxiter=800)
assert info==0
v=v.reshape(shape)
vr=np.rint(v.real*D).astype(np.int64)
vi=np.rint(v.imag*D).astype(np.int64)
assert max(abs(vr).max(),abs(vi).max())<4*D
er=648*vr+2*cell_sum(vr); ei=648*vi+2*cell_sum(vi)
for a,b,m in hops:
    mr=np.rint(2*m.real).astype(np.int64); mi=np.rint(2*m.imag).astype(np.int64)
    assert np.array_equal(mr+1j*mi,2*m)
    er[a]-=81*(vr[b]@mr-vi[b]@mi)
    ei[a]-=81*(vr[b]@mi+vi[b]@mr)
er[x+(0,)]-=162*D
ss=sum(int(a)**2 for a in er.flat)+sum(int(a)**2 for a in ei.flat)
errint=isqrt(ss)+(int(isqrt(ss)**2<ss))
# The exact side-9 scalar Dirichlet gap is 4(1-cos(pi/10)) > 1/6:
# cos(pi/10)^2=(5+sqrt(5))/8 < (23/24)^2.
assert (8*F(23,24)**2-5)**2>5 and 8*F(23,24)**2>5
err=6*F(errint,162*D)
best=None
for (mu,s),proj in P.items():
    face=0 if s<0 else n-1
    z=[4]*4; z[mu]=face; z=tuple(z)
    y=list(z); y[mu]+=s; y=tuple(y)
    pr=np.rint(2*proj.real).astype(np.int64); pi=np.rint(2*proj.imag).astype(np.int64)
    br=pr@vr[z]-pi@vi[z]; bi=pi@vr[z]+pr@vi[z]
    j=int(np.argmax(np.maximum(abs(br),abs(bi))))
    lower=F(int(max(abs(br[j]),abs(bi[j]))),2*D)-err
    row=(lower,y,j,int(br[j]),int(bi[j]))
    if best is None or row>best:
        best=row
lower,y,j,re,im=best
assert lower>35*F(1,69000)
# e>8/3 already suffices to certify a rational upper ceiling.
assert F(3,32*(9**4+1)) < F(1,69000)
print('identity m=0 core e0:',x,'outlet:',y,'spin component:',j)
print('rounded Gaussian numerator / (2D):',re,im)
print('exact integer residual sum of squares:',ss,'rounded sqrt:',errint)
print('certified lower:',str(lower),float(lower))
print('W5 ceiling < 1/69000 (full patch + outlet), separation > 35x')
