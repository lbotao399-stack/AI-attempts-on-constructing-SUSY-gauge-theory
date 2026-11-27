from fractions import Fraction as F
import math

def mul(a,b):
    w,x,y,z=a; r,i,j,k=b
    return (w*r-x*i-y*j-z*k, w*i+x*r+y*k-z*j,
            w*j-x*k+y*r+z*i, w*k+x*j-y*i+z*r)
q=(F(3,5),0,0,F(4,5))
qi=(q[0],0,0,-q[-1])
T=(0,1,0,0)
v_plus=(F(3,5),F(4,5),0,0)
v_minus=(v_plus[0],-v_plus[1],0,0)
assert mul(v_plus,qi)[0] == mul(v_minus,qi)[0] == F(9,25)
assert mul(mul(T,v_plus),qi)[0] == -F(12,25)
assert mul(mul(T,v_minus),qi)[0] == F(12,25)
# Exact power-series moment ratios for Haar spherical q-axis, |t|<1.
t=F(16,25); terms=24
I=sum(t**(2*n)/math.factorial(2*n+1) for n in range(terms))
J=sum(t**(2*n+1)*F(2*n+2,math.factorial(2*n+3)) for n in range(terms))
I_rem=F(2)*t**(2*terms)/math.factorial(2*terms+1)
J_rem=F(2)*t**(2*terms+1)*F(2*terms+2,math.factorial(2*terms+3))
assert F(1,5) < J/(I+I_rem) < (J+J_rem)/I < F(21,100)
score_min=F(12,25)*(1-(J+J_rem)/I)
score_max=F(12,25)*(1-J/(I+I_rem))
assert F(37,100) < score_min < score_max < F(39,100)
print("equal body / opposite transverse scores:", -F(12,25), F(12,25))
print("class longitudinal score in (0.37, 0.39); radial is its negative")
