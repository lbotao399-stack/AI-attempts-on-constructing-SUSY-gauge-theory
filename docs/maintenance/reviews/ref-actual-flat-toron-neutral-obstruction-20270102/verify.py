import mpmath as m
from itertools import product
m.mp.dps=60
I=m.j
# Literal gamma_i at i=1, s=0,t=3 gives -1. Other gamma entries
# at (0,3) are -i for i=0, 0 for i=2,3.
gam=[-I,-1,0,0]
def entry(n,eps):
    out=0
    for charge in [-1,1]:
      # color matrix entry P_plus[0,1]=-i/2, P_minus[0,1]=+i/2
      proj=-charge*I/2
      for js in product(range(n),repeat=4):
        z=[(2*j+1)*m.pi/n+charge*(m.pi/n+(eps if i==1 else 0))
           for i,j in enumerate(js)]
        a=sum(1-m.cos(t) for t in z)-1
        b2=sum(m.sin(t)**2 for t in z)
        h=m.sqrt(a*a+b2)
        # Stable evaluation near a<0: h+a=b²/(h-a).
        denom=b2/(h-a) if a<0 else h+a
        out+=proj*(-I*sum(g*m.sin(t) for g,t in zip(gam,z))/denom)
    return out/n**4
for n in [1,2,3,4]:
    eps=m.mpf('1e-24')
    got=n**4*eps*entry(n,eps)
    assert abs(got-2)<m.mpf('1e-19'),(n,got)
    print(n,m.nstr(got,30))
print("PASS 4 exact-geometry high-precision Fourier limits")
