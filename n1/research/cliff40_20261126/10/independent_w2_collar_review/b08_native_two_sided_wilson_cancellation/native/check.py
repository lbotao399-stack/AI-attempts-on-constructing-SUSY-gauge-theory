from fractions import Fraction as F
V=36**3; q=6*V; m=F(1,2592); k=1/(2*(m+4))
assert q==279936 and 10*q==2799360
assert 2*k/(1-6*k)==1-F(1,2593)
assert F(3,2)*q*2==3*q
# Symmetric joint-kernel regrouping, rational branch example.
phi=[F(1,3),F(7,9)]
K=[[F(3,4),F(1,4)],[F(1,4),F(3,4)]]
p=[F(3),F(7,5)]
w=lambda i,j:phi[i]*K[i][j]*phi[j]
D=sum(w(i,j)*p[j]**2 for i in range(2) for j in range(2))
cross=sum(w(i,j)*p[i]*p[j] for i in range(2) for j in range(2))
assert D-cross==sum(w(i,j)*(p[i]-p[j])**2/2 for i in range(2) for j in range(2))
print('PASS explicit positive native mass margin, mode count, and symmetric joint slack')
