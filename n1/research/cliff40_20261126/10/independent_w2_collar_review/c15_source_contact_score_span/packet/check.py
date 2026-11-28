from fractions import Fraction as F
from itertools import product
def m(v):return sum(v,F(0))/len(v)
def cov(v,w):return m([a*b for a,b in zip(v,w)])-m(v)*m(w)
x=(F(1),)*3; y=(F(5,4),F(1,2),F(5,4)); s=(-1,0,1);t=(1,-2,1)
assert m(x)==m(y)==1 and cov(x,s)==cov(y,s)==0
assert cov(x,t)==0 and cov(y,t)==F(1,2)
for a in (F(1),F(2),F(7,11)):
 inv=(F(1,2),F(1,2),1/a,1/a)
 assert inv[:2]==(F(1,2),F(1,2)) and inv[2]==1/a
for b,c,shift in product(range(-4,5),repeat=3):
 f=[F(1)+F(shift,100)*a for a in t]
 assert min(f)>0 and m(f)==1 and cov(f,s)==0
 assert cov(f,[b+c*a for a in s])==0
 assert cov(f,t)==F(shift,50)
print("PASS exact three-atom contact obstruction and 729 weighted span controls")
