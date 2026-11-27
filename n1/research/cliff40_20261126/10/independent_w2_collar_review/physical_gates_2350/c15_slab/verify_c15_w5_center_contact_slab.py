from fractions import Fraction as F
a=F(255,257); j=F(15,17)
c=j*(1-a*a)**2
d=1-F(127,128)*a
assert c==F(15,17)*F(1024,66049)**2 and d==F(511,32896)
assert F(16,1000)<36*(c+d*d)<F(17,1000)
for a in map(lambda x:F(x,10),range(-9,10)):
 for b in map(lambda x:F(x,10),range(-9,10)):
  for j in (F(-15,17),F(0),F(15,17)):
   C=j*(1-a*a)*(1-b*b)/(1+j*a*b)**2
   b_eff=(b+a*j)/(1+a*b*j)
   assert abs(C)<=abs(j)
   assert C==(1-b_eff*b_eff)*j*(1-a*a)/(1-a*a*j*j)
print("PASS slab exact fractions, conditional identity, absolute bound",float(c),float(d),float(36*(c+d*d)))

