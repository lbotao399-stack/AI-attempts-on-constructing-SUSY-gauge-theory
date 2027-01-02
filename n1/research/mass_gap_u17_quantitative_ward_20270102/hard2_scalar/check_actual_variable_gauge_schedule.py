import math
import random
r=random.Random(142)
a=11/(3*math.pi**2)
ncheck=0
for _ in range(100):
    q=r.randint(1,4)
    e=0
    x=math.exp(16)
    for j in range(6,16):
        c=r.randint(1,80); b=r.randint(1,100); extra=r.randint(1,100)
        # exact threshold 1+8*2*c/(1/2)=1+32c
        req=max(1+32*c,b,extra)+1
        en=e+q*(req+1)
        L=3**en
        assert en>e and L%2==1 and L>=3
        assert L**2>b and 32*c<L**2 and L>=extra
        e=en
        # simulate finite plateaux by exact algebraic increment count
        d=a*e*math.log(3)
        delay=max(math.exp(16),d,r.uniform(1,3)*x)
        k=max(0,math.ceil((delay-x)/d))
        x+=k*d
        assert x>=delay-1e-7
        y=x+d
        b0=math.ceil(math.log(x)**2); b1=math.ceil(math.log(y)**2)
        assert y<=2*x
        assert b1*b1<3*b0*b0
        assert b0*b0*L>=b1*b1
        assert math.sqrt(y/x)<2
        x=y
        ncheck+=1
print("PASS",ncheck,"variable powers-three transitions, exact integer plateau and side bounds")
