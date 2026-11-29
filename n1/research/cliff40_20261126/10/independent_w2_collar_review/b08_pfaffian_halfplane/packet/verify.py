from sympy import Matrix, eye, Poly, QQ, Rational, symbols, zeros, expand
m=symbols('m')
trials=0
# Pinned spatial-zero sector with identity spatial links, one rational
# adjoint temporal rotation, and an AP seam.
for nt in (2,3,4):
 for a in (Rational(0),Rational(1,3),Rational(1),Rational(5,2)):
  c,s=(1-a*a)/(1+a*a),2*a/(1+a*a)
  R=Matrix([[c,-s,0],[s,c,0],[0,0,1]])
  assert R.T*R==eye(3) and R.det()==1
  T=zeros(3*nt)
  for j in range(nt-1):
   T[3*j:3*j+3,3*j+3:3*j+6]=eye(3)
  T[-3:,:3]=-R
  assert T.T*T==eye(3*nt)
  # Temporal gamma eigenspaces are each two-dimensional.
  d1=Poly(T.charpoly().as_expr().subs(T.charpoly().gen,m+1),m,domain=QQ)
  d2=Poly(T.T.charpoly().as_expr().subs(T.T.charpoly().gen,m+1),m,domain=QQ)
  z=(m+1)**nt
  exact=Poly(expand((z+1)*(z*z+2*c*z+1)),m,domain=QQ)
  assert d1==d2==exact
  p=d1*d2
  assert all(k>=0 for k in p.all_coeffs()) and p.degree()==6*nt
  for mass in (Rational(1,2592),Rational(1,80),Rational(5,4)):
   qp=p.diff().eval(mass)/p.eval(mass)
   assert 0<qp<=p.degree()/mass
   assert p.eval(mass)>=mass**p.degree()
   h=mass/3
   assert 1<=p.eval(mass+h)/p.eval(mass)<=(1+h/mass)**p.degree()
   trials+=1
print('12 exact AP temporal Wilson polynomials; '+str(trials)+' positive-mass inequalities; no marked-current result')
