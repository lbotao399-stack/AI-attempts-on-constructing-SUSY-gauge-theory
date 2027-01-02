import itertools as it
import cmath
import math
import random
r=random.Random(20270102)
L=3; M=5; N=L*M
D=tuple(it.product(range(-1,2),repeat=4))
err=0
for j in (1,2):
  for case in range(15):
    p0=tuple(r.randrange(-2,3) for _ in range(4))
    l=tuple(r.randrange(-1,2) for _ in range(4))
    p=tuple(2*math.pi*h/M for h in p0)
    k=tuple((h+2*math.pi*a)/L for h,a in zip(p,l))
    y=tuple(r.randrange(M) for _ in range(4)); i=r.randrange(4)
    wave=lambda x,q: cmath.exp(1j*sum(a*b for a,b in zip(x,q)))
    # Literal independent ordered box offsets, path wraps on actual torus.
    direct=0j
    for ds in it.product(D,repeat=j):
      z=tuple(L*y[d]+sum(u[d] for u in ds) for d in range(4))
      for h in range(L):
        x=tuple((v+(h if d==i else 0))%N for d,v in enumerate(z))
        direct+=wave(x,k)
    direct/=len(D)**j
    box=sum(wave(d,k) for d in D)/len(D)
    expected=wave(y,p)*box**j*sum(cmath.exp(1j*h*k[i]) for h in range(L))
    err=max(err,abs(direct-expected))
    assert abs(direct-expected)<1e-10
    # Actual single shared site amplitude: finite forward difference on periodic coarse torus.
    gamma=complex(r.random(),r.random()); yp=list(y); yp[i]=(yp[i]+1)%M
    diff=gamma*(wave(yp,p)-wave(y,p))
    target=gamma*wave(y,p)*(cmath.exp(1j*p[i])-1)
    assert abs(diff-target)<1e-12
print("PASS 30 actual ordered-box alias and shared periodic gradient diagnostics; max error",err)
