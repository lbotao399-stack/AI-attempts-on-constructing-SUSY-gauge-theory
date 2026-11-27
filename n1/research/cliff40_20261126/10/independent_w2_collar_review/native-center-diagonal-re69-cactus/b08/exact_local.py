from sympy import Matrix,Rational as F,eye,zeros,simplify
a,b=F(22521,10**6),F(37839,10**6);h=a-b
d0=F(1,5)
for w,x,y,z in ((F(1),F(0),F(0),F(0)),(F(3,5),F(4,5),F(0),F(0)),(F(1,2),)*4,(F(3,5),F(0),F(0),F(4,5))):
 R=Matrix([[1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],[2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],[2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)]])
 v=1-w*w;d=1+4*h*(1+h)*v;n=2*(1+2*h)*(x*x+y*y)/d
 det=[]
 for k in (-1,1):
  G=Matrix.vstack(Matrix.hstack(d0*eye(3),(a-k*b)*eye(3)),Matrix.hstack((a+k*b)*eye(3),d0*eye(3)))
  Q=Matrix.vstack(Matrix.hstack(zeros(3),eye(3)-R if k<0 else zeros(3)),Matrix.hstack(eye(3)-R.T if k>0 else zeros(3),zeros(3)))
  K=eye(6)+G*Q;C=Q*K.inv()
  assert K.det()==d
  assert C[2,5]==n if k<0 else C[5,2]==n
  det.append(K.det())
 assert det[0]*det[1]==d*d # physical spin multiplicities then positive Pf gives d²
print('4 exact quaternion controls passed in both native chiral sectors, including axis-zero and shape')
