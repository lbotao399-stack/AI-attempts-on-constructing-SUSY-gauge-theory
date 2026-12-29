import sympy as s
I=s.I
Z=s.zeros(2);Id2=s.eye(2)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
G=[Z.row_join(-I*a).col_join((I*a).row_join(Z)) for a in sig]+[Z.row_join(Id2).col_join(Id2.row_join(Z))]
n=s.Matrix([-I,-1,0,0]);m=s.Matrix([0,0,I,-1]);pn=s.Matrix([I/2,-s.Rational(1,2),0,0]);pm=s.Matrix([0,0,-I/2,-s.Rational(1,2)])
k=s.Matrix(s.symbols('k0:4'));u,v=s.symbols('u v')
def gam(x):return sum((a*b for a,b in zip(x,G)),s.zeros(4))
def avg(f):
 z=0
 for e,c in s.Poly(s.expand(f),*k).terms():
  if any(x%2 for x in e):continue
  den=s.prod(4+2*j for j in range(sum(e)//2))
  num=s.prod(s.factorial2(x-1) if x else 1 for x in e)
  z+=c*num/den
 return s.simplify(z)
sn=k.dot(n);sm=k.dot(m); cN=-I*sn;cM=-I*sm;vg=-I*(sn*m-sm*n)
vals=[];jets=[]
for d,e in [(1,2),(2,1),(0,2),(2,0)]:
 dirs=[pm,pm,pn];slots=[3,3,2]
 ell=v*dirs[e];p=k+u*dirs[d]+ell
 b=s.Matrix([a[1,slots[e]] for a in G])
 # contract gauge variation with same current spectator b, gauge input k
 G0=vg
 # Gmix= -(n(a)m(b)-m(a)n(b)) - i((2k+ell)·b G0 + 2ell (G0·b) -2b (ell·G0)) over |k+ell|²
 M=-(n*b.dot(m)-m*b.dot(n))-I*((2*k+ell).dot(b)*G0+2*ell*G0.dot(b)-2*b*ell.dot(G0))
 response=I*gam(p)*gam(M)
 z2=response[2,slots[d]];z3=response[3,slots[d]];sN=I*p.dot(n)
 z=(-z2*cN*cM+z3*cN*cN-z3*sN*cN+z2*sN*cM)/6 if {d,e}=={1,2} else z2*cN/6
 a=2*u*k.dot(dirs[d])+2*v*k.dot(dirs[e]);b=2*v*k.dot(dirs[e])
 den=sum((-a)**j for j in range(d+e+1))*sum((-b)**j for j in range(d+e+1))
 jet=s.expand(z*den).coeff(u,d).coeff(v,e)*(-I)**(d+e)
 ans=avg(jet); vals.append(ans);jets.append(s.Poly(jet,*k))
 print(d,e,ans,flush=True)
print('gauge sphere residue',s.simplify(sum(vals)))
H=sum(jets,s.Poly(0,*k));A=k[0]**2+k[1]**2;B=k[2]**2+k[3]**2
red=s.rem(H.as_expr(),A+B-1,k[3]);print('reduced factor',s.factor(red))
print('plane swap rem',s.rem(H.as_expr()+H.as_expr().subs(dict(zip(k,[k[2],k[3],k[0],k[1]])),simultaneous=True),A+B-1,k[3]))
assert sum(vals)==0
target=-2*(2*A-1)*(8*A*B-1)/3
assert s.rem(H.as_expr()-target,A+B-1,k[3])==0
print('PASS gauge homogeneous opposite spin kernel pointwise')
