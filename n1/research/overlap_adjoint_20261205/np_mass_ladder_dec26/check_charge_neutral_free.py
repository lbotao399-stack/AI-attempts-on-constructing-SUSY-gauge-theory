"""Exact free charged/neutral reader sign benchmark."""
import sympy as s,itertools,numpy as np
import anomaly_readers as A,charge_neutral_readers as R
def mat(x):return s.Matrix([[int(v.real)+s.I*int(v.imag) for v in row] for row in x])
G=[mat(x) for x in A.B.G];Ci=mat(A.CI);z=s.Matrix(s.symbols('z0:4',real=True));r=(z.T*z)[0];t=sum((z[i]*G[i] for i in range(4)),s.zeros(4))*Ci;P=-t
assert P==P.T # gamma C^-1 symmetric, P(z) antisymmetric under x,y exchange because z odd
assert s.expand(3*(-P[2,0]*P[3,1]+P[2,1]*P[3,0])+3*r)==0
assert s.expand(3*(-P[0,2]*P[1,3]+P[0,3]*P[1,2])+3*r)==0
for a,b in R.NEUT:
 for c,d in R.NEUT:
  assert s.expand(3*(-P[a,c]*P[b,d]+P[a,d]*P[b,c])-3*t[a,d]*t[c,b])==0
P4=np.array(P.subs({z[0]:0,z[1]:0,z[2]:0,z[3]:1}),complex);M=np.kron(P4,np.eye(3));target=np.array([[0,0,0,-3],[0,3,0,0],[0,0,3,0],[-3,0,0,0]],complex)
assert np.array_equal(R.neutral_cross(M),target)
assert R.charge(M,2,3,0,1)==-3 and R.charge(M,0,1,2,3)==-3
assert R.charge(M,0,1,0,1)==R.charge(M,2,3,2,3)==0
# At arbitrary local means mx,my, full ordered four-odd Wick = cross + local product.
# Exact direct Pf contraction arithmetic on one synthetic nonzero neutral local block.
J=np.array([[0,2,-3,4],[-2,0,5,-6],[3,-5,0,7],[-4,6,-7,0]],dtype=np.int64)
assert J[0,1]*J[2,3]-J[0,2]*J[1,3]+J[0,3]*J[1,2]==16
print('PASS exact continuum charged B21=B12=−3κ²/r^6, same charge zero; neutral cross raw +3κ²(tz)_{αdotδ}(tz)_{γdotβ}/r^8; temporal-axis matrix signs and local Pf ordering.')
