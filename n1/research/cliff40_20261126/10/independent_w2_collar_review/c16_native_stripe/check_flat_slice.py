from fractions import Fraction as F
from itertools import product
N=16;e=F(1,100)
c=(1-e*e)/(1+e*e); s=2*e/(1+e*e)
assert c*c+s*s==1
h={(0): (c,s), (15): (F(0),F(1))}
q=[h.get(t,(F(1),F(0))) for t,x,y,z in product(range(N),repeat=4) if x%2==0]
X=sum(x for _,x in q); Y=sum(y for y,_ in q)
assert len(q)==32768 and q.count((c,s))==2048 and q.count((F(0),F(1)))==2048
assert X==2048*(1+s) and Y==28672+2048*c
print("PASS exact flat-slice native predictor scores:",X,Y)
