from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
p=Path(__file__).resolve().parent/'verify_c15_forest_407_true_spatial_moment.py'
src=p.read_bytes()
assert sha256(src).hexdigest()=='db9d690a97c5440958d08546108ebd24e5b0bcb267ed37dabc421a0d7e7a0ca4'
en={'__file__':str(p)}
exec(compile(src,str(p),'exec'),en)
a=F(118,100)
q=F(328,1000)
r=F(3184,100)
# Leaf axial displacement between actual determinant law and base vMF.
assert F(3)/(2*r)<q*q/2
delta=F(84,1000)
assert (q*q/2)**2+(a*q*q/2)**2<delta**2
b=F(53,10)
assert a+48*delta<b
c=F(3984,100); s=F(375,10)
assert 6*8*c/(c+8)*(1-F(3)/(2*(c-8)))-F(16,100)>s
z=F(42,100)
assert (s-b*b/4)*z*z-b*z-3>0
M=F(104,1000)
assert F(160,1000)*z*z+F(430,1000)*F(174,1000)<M
es=en['es']
kx,v,Y,h0,h1,u = (en[key] for key in ('k','v','Y','h0','h1','u'))
a0,aS=en['a0'],en['aS']
pref=es(u*M+v*Y+h0+6*h1)[1]*F(115,100)*F(1278,1000)*F(1001,1000)*F(1005,1000)
lo=[]
for r,l,b,w in ((F(140,1000),F(187,1000),F(1074,10**4),F(345,1000)),(F(124,1000),F(151,1000),F(968,10**4),F(429,1000))):
 r=F(1006,1000)*r+F(1,1000);l=F(1006,1000)*l+F(1,1000)
 assert F(1005,1000)*M*(a0*r+aS*l)<b*b
 lo.append(w/es(F(138,1000)+(F(1,10)+h0)*r+6*(F(1,10)+h1)*l+kx*b)[1]*F(1265,1000)/F(1001,1000))
assert lo[0]/(lo[0]+F(810,1000)*pref)>F(193,10**4)
assert F(757,1000)*pref/(F(757,1000)*pref+lo[1])<F(9702,10**4)
print('PASS actual 53 interacting center marginal responses, same 407 cell .0193<p<.9702')
