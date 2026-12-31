#!/usr/bin/env python3
# Literal native WvSymbol.lean momentum / curvatureSymbol, gammaSpin in U01;
# physical time is old axis4=native index3. All calculations exact symbolic.
import sympy as s
I=s.I
z0,z1,w0,w1=s.symbols('z0 z1 w0 w1')
g=[s.Matrix(v) for v in [
[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]]
k=[-I*(z0*w0-z1*w1),z0*w0+z1*w1,I*(z1*w0+z0*w1),z0*w1-z1*w0]
D=sum((a*b for a,b in zip(k,g)),s.zeros(4))
Z=s.zeros(4,1)
assert s.expand(sum(a*a for a in k))==0
assert (D*s.Matrix([z0,z1,0,0])).applyfunc(s.expand)==Z
assert (D*s.Matrix([0,0,w0,w1])).applyfunc(s.expand)==Z
assert D[:2,2:]==2*s.Matrix([z0,z1])*s.Matrix([[w1,-w0]])
assert D[2:,:2]==2*s.Matrix([w0,w1])*s.Matrix([[-z1,z0]])
# Both curvature polarizations, exactly native WvSymbol.
left=[-2*I*z0*z1,z0*z0+z1*z1,-I*(z0*z0-z1*z1),I*(z0*z0-z1*z1),z0*z0+z1*z1,2*I*z0*z1]
# native e=u-v (u=z0²+z1²), right f=-2i w0w1
right=[-2*I*w0*w1,w0*w0+w1*w1,I*(w0*w0-w1*w1),I*(w0*w0-w1*w1),-(w0*w0+w1*w1),-2*I*w0*w1]
for pol,a in enumerate((left,right)):
 F=s.zeros(4)
 q=0
 for i in range(4):
  for j in range(i+1,4):
   F[i,j]=a[q]; F[j,i]=-a[q];q+=1
 assert all(s.expand(sum(k[i]*F[i,j] for i in range(4)))==0 for j in range(4))
 # Euclidean Hodge star on antisymmetric tensors.
 star=s.Matrix(4,4,lambda i,j: sum(s.LeviCivita(i,j,l,m)*F[l,m] for l in range(4) for m in range(4))/2)
 assert (star-(-1 if pol==0 else 1)*F).applyfunc(s.expand)==s.zeros(4)
 assert all(s.expand(k[i]*F[j,l]+k[j]*F[l,i]+k[l]*F[i,j])==0
            for i in range(4) for j in range(4) for l in range(4))
# Exact positive-energy real chart: w = eps*bar z.
a,b,c,d=s.symbols('a b c d',real=True)
z={z0:a+I*b,z1:c+I*d,w0:c-I*d,w1:-a+I*b}
kr=[s.expand(v.subs(z,simultaneous=True)) for v in k]
p=[s.simplify(v/I) for v in kr[:3]]
omega=a*a+b*b+c*c+d*d
assert kr[3]==-omega and all(v.is_real for v in p)
assert s.expand(sum(v*v for v in p)-omega*omega)==0
print('PASS native WvSymbol both spinor kernels (rank1 each), both curvature Bianchi/Maxwell, exact old-time positive-energy chart w=eps*bar(z).')
print('spatial momenta:',p,'time derivative:',kr[3])
