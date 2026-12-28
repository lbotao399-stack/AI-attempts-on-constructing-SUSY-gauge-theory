from fractions import Fraction as F
from math import nextafter,inf
rows=[
('source lower','1.1528744135731543','1.1528744135746325'),
('source-first cross','0.638156814511725','0.6381584583701696'),
('BCH A2','0.08220979200300846','0.08220979200325464'),
('BCH A3','0','0'),
('Wilson','-0.0031849816026977605','-0.0031849815781221304'),
('parallel noise','-0.0012605701280312895','-0.0012605701238592865'),
('opposite noise','-0.1049356311416826','-0.10493562471687456'),
('symmetric exchange','-0.22887884764917538','-0.22885379605874415')]
def bounds(rows):return sum(F(a) for _,a,b in rows),sum(F(b) for _,a,b in rows)
def outward(x,upper):
 v=float(x)
 if (F.from_float(v)<x if upper else F.from_float(v)>x):v=nextafter(v,inf if upper else -inf)
 return v
def fmt(x):return outward(x[0],False),outward(x[1],True)
lo,hi=bounds(rows);assert hi<3
print('K0:K2',fmt(bounds(rows[2:])))
print('full structural hE',fmt((lo,hi)))
print('conditional raw factor times beta',fmt(((3-hi)/2,(3-lo)/2)))
