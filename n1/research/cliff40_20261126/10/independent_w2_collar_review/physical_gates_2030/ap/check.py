from fractions import Fraction as F
N=6
# Raw Wilson AP partner signs after changing time argument to N-t.
# i=0 trace, i=1 trace gamma0; temporal tensor sign + (chi), - (T,S).
for a in (1,-1):
 for i in (0,1):
    mir=-a*(-1)**i
    data={1:F(2),2:F(3),3:F(0) if mir==-1 else F(5)}
    data[5]=mir*data[1];data[4]=mir*data[2]
    dx=lambda t:(data[t+1]-data[t-1])/2
    assert dx(4)==-mir*dx(2)
    if a==-1 and i==1: assert data[3]==0 and dx(2)==-data[1]/2
# Same t=2 one collared Haar pairing permits either sign despite identical partner laws.
assert -F(2)/2<0<-F(-2)/2
print('PASS AP mirror, t2 actual T/S gamma0 t3 zero, midpoint determinant degeneration')
