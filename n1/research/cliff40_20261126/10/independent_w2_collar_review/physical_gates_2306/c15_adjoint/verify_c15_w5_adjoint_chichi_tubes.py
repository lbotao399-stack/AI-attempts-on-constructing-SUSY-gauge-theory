from fractions import Fraction as F
for q in (2,10,100,1000):
    e=F(1,q); t=(1-e*e)/(1+e*e); s=2*e/(1+e*e)
    assert t*t+s*s==1
    # trace of (I+Ad(q))/2 times its transpose: 1+2t²
    c=t*t-s*s; d=2*t*s
    P=((1,0,0),(0,(1+c)/2,-d/2),(0,d/2,(1+c)/2))
    h=sum(x*x for row in P for x in row)
    assert h==1+2*t*t and 3-h==8*e*e/(1+e*e)**2>0
r=F(210125,13745586176)
k=r/(2*(1+2*r)**2)
for ratio in (r/2,r,2*r):
    p=1/(1+ratio)
    assert p*(1-p)>=k
print("PASS exact native adjoint two-shortest-path insertion and matched-tube mass bound")

