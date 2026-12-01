from fractions import Fraction as F
from random import Random
r=Random(541)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sq(a):return dot(a,a)
checks=0
for _ in range(512):
    u=[[F(r.randrange(1,8),7) for _ in range(2)] for _ in range(2)]
    b=[[F(r.randrange(-5,8),9) for _ in range(2)] for _ in range(2)]
    e=[[x-y for x,y in zip(us,bs)] for us,bs in zip(u,b)]
    gp,gm=map(sq,u)
    G=gp+gm
    B=sum(map(sq,b));E=sum(map(sq,e))
    mp,mm=[dot(us,bs) for us,bs in zip(u,b)]
    M=mp+mm
    L=sq(e[0])+sq(b[1])
    C=2*(gm*mp-gp*mm)
    ap=dot(u[0],e[0])/gp
    am=mm/gm
    assert 2*M==G+B-E
    assert 2*mp==gp+B-L
    assert C==gm*B+gp*E-G*L
    assert B-mp*mp/gp-mm*mm/gm==B-M*M/G-C*C/(4*G*gp*gm)
    assert G*(gp*ap*ap+gm*am*am)==(M-gp)**2+gp*gm*(ap+am)**2
    assert G*L-(M-gp)**2>=gp*gm*(ap+am)**2
    checks+=6
for n in range(6,61,6):
    q=F(n-1,n); t=n//3
    # Actual two AP arcs for each marked linear CAR mode, spectator cancels.
    G=2*((q**(t-1)+q**(n-t+1))-(q**(t+1)+q**(n-t-1)))/(2*(1+q**n))
    c2=2*(q**t+q**(n-t))/(1+q**n)
    K=(1+q**t)/(1-q**t)
    for s in [-1,1]:
        alp,eps=F(1,2),F(1,8)
        b=[alp+s*eps,alp-s*eps]
        e=[1-x for x in b]
        C=G*G*(b[0]-b[1])/2
        assert C==s*eps*G*G
        assert b[0]**2+b[1]**2==2*(alp**2+eps**2)
        assert e[0]**2+e[1]**2==2*((1-alp)**2+eps**2)
        assert G>0 and K>0 and c2*(1-alp)*G>0
        checks+=4
print(f"{checks} exact folded shared-leakage and AP sign checks passed")

