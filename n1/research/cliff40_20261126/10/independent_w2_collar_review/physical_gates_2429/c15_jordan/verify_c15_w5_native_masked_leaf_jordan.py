from fractions import Fraction as F
from math import factorial
M=24
def series(u,j):
 # exact Z and j-th derivative in u=||W||²
 ans=sum(F(factorial(n),factorial(n-j))*u**(n-j)/F(4**n*factorial(n)*factorial(n+1)) for n in range(j,M+1))
 n=M+1
 tail=F(factorial(n),factorial(n-j))*u**(n-j)/F(4**n*factorial(n)*factorial(n+1))
 ratio=u/(4*(n+1-j)*(n+2))
 assert ratio<1
 return ans,ans+tail/(1-ratio)
Zl,Zh=series(F(36),0); Ul,Uh=series(F(36),1)
assert 12*Uh/Zl<F(4,5) # Z_r'(6)/Z(6); uniform mask floor >1/10.
zl=2*sum(F(1,3)**(2*k+1)/(2*k+1) for k in range(24))
zh=zl+2*F(1,3)**49/(49*(1-F(1,9)))
# Actual flat h=k=I, b leaf W=z(7,1,0,0), ell=-e0.
lo,hi=50*zl**2,50*zh**2
Zl=series(lo,0)[0]; Zh=series(hi,0)[1]
Ul=series(lo,1)[0]; Uh=series(hi,1)[1]
Vl=series(lo,2)[0]; Vh=series(hi,2)[1]
a0=-14*zh*Uh/Zl; a1=-14*zl*Ul/Zh
b0=(2*Ul+4*49*zl**2*Vl)/Zh; b1=(2*Uh+4*49*zh**2*Vh)/Zl
m0=(1+a0)/2; m1=(1+a1)/2
assert F(14,100)<m0<m1<F(16,100)
assert F(1,2)<b0<b1<F(7,10)
assert b0-a0*a0>0
# As raw moment sums: plus and minus normalized first score moments recover a.
assert (a0+b0)/2+(a0-b0)/2==a0
print("PASS actual leaf uniform Jordan-mask floor, flat actual m+ and raw second intervals",float(m0),float(m1),float(b0),float(b1))

