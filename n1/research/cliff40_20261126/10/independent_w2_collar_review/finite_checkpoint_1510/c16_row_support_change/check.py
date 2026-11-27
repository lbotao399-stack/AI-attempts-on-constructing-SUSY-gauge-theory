from fractions import Fraction as F
I=(F(1),F(0),F(0),F(0)); B=(0,1,0,0);A=(F(3,5),0,0,F(4,5))
def mul(p,q):
 a,b,c,d=p;e,f,g,h=q
 return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e
def inv(q):return q[0],-q[1],-q[2],-q[3]
def tau(q):return q[0]
def score(v,q):return tau(mul(mul(B,v),inv(q)))
def E(x):return sum(x,F())/len(x)
rows=[]
for S in (-1,1):
 for x,y in ((1,0),(0,1),(-1,0),(0,-1)):
    q=(0,x,y,0); partner=tuple(S*v for v in q)
    # Three edges: pivot q, active partner, spectator q; all terminal factors identical.
    assert tau(mul(I,inv(partner)))==tau(mul(A,inv(partner)))==0
    rows.append((S,score(I,q),score(I,partner),score(A,partner)))
assert all(E([a[i] for a in rows])==0 for i in range(4))
old=E([s*p*f for s,p,f,_ in rows]);new=E([s*p*g for s,p,_,g in rows])
assert (old,new,new-old)==(F(1,2),F(3,10),F(-1,5))
print('PASS same terminal law, nonzero changed-score covariance:',old,new)
