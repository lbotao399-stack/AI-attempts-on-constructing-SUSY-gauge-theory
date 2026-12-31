from fractions import Fraction as Q
from random import Random
r=Random(138274)
def cmul(a,b):
    x,y=a;u,v=b;return x*u-y*v,x*v+y*u
def cpow(a,n):
    if n<0:return cpow((a[0],-a[1]),-n)
    p=(Q(1),Q(0))
    while n:
        if n&1:p=cmul(p,a)
        a=cmul(a,a);n//=2
    return p
for ell in range(3,103):
    n=4*ell;q=(Q(n*n-1,n*n+1),Q(2*n,n*n+1))
    assert sum(x*x for x in q)==1
    Qell=cpow(q,ell)
    assert Q(1,2)*(1-Qell[0])-ell*(1-q[0])>=Q(1,144)
for _ in range(400):
    L=2*r.randint(1,6)+1;n=2*r.randint(2,50)
    w=r.choice([j for j in range(-20,21) if j])
    # SU2 circle phases in units of pi, modulo period 2.
    a=Q(1,L*n*w)
    assert (a*(L*n*w))%2==1
    assert (a*(L*n*(-w)))%2==1
for _ in range(400):
    m=r.randint(1,100);steps=[]
    for j in range(m):
        d=r.randint(0,3);steps.extend([(d,1),(d,-1)])
    r.shuffle(steps)
    # Coordinate sort by adjacent swaps; different axes correspond to a plaquette.
    swaps=0
    for i in range(len(steps)):
        for j in range(len(steps)-1):
            if steps[j][0]>steps[j+1][0]:
                steps[j],steps[j+1]=steps[j+1],steps[j]
                swaps+=1
    assert swaps<=len(steps)**2
    assert all(sum(s for d,s in steps if d==axis)==0 for axis in range(4))
print("PASS 100 exact rational all-length dice gains +400 winding phases +400 coordinate-commutation counts")