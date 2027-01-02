from itertools import product
from fractions import Fraction as F
# exact scalar source/wing split and two-arm product variation
values=[F(0),F(1,3),F(-2),F(9,7)]
n=0
for raw,flat,a,b,c,d,g in product(values,repeat=7):
 if not(0<=g<=1):continue
 assert g*a*b*raw-c*d*flat==(g*c*d*raw-c*d*flat)+g*(a*b-c*d)*raw
 assert a*b-c*d==(a-c)*b+c*(b-d)
 n+=1
print("PASS exact correlated product decompositions",n)
