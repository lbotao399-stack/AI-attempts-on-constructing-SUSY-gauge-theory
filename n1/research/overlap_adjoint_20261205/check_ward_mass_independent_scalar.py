from itertools import combinations, product
from flint import arb, ctx
from functools import lru_cache
import sys
ctx.prec=156
def check(N):
    s=N//3
    clocks=(s,s-1,s+1)
    @lru_cache(None)
    def trig(j): return (arb(j)/N).sin_cos_pi()
    channels=[arb(0) for i in clocks]
    for ks in product(range(N),repeat=3):
        cs=[trig(j)[1] for j in ks]
        ds=[2*trig(j)[0] for j in ks]
        vs=[trig(2*j)[0] for j in ks]
        ub=1+sum(d*d for d in ds)/2
        A=3*(1+ub)*sum(h*h*(2*(ub-1)-d*d) for d,h in zip(ds,cs))/4
        B=3*sum(cs[m]**2*cs[n]**2*(ds[m]**2+ds[n]**2) for m,n in combinations(range(3),2))/2
        L=3*sum(cs[n]**2*vs[m]**2+cs[m]**2*vs[n]**2 for m,n in combinations(range(3),2))/2
        if any(ks):
            v=1/(ub+(ub**2-1).sqrt())
            norm2=1+sum(w*w for w in vs); a=ub-1
            F=[1/((a*a+norm2-2*a*trig(2*j+1)[1]).sqrt()+a-trig(2*j+1)[1]) for j in range(N)]
        for i,t in enumerate(clocks):
            contact=(3*sum(h*h for h in cs)/4 if t in (1,N-1) else 0)
            if any(ks):
                G=(v**t+v**(N-t))/((ub**2-1).sqrt()*(1-v**N))
                V=(v**t-v**(N-t))/(1-v**N)
                H=sum(trig((2*j+1)*t)[1]*f for j,f in enumerate(F))/N
                U=sum(trig((2*j+1)*t)[0]*trig(2*j+1)[0]*f for j,f in enumerate(F))/N
                e=contact-A*G; b=B*G; x=L*V*H
            else:
                e=contact-arb(6)/N; b=arb(3)/N; U=1; x=0
            channels[i]+=4*((e-b)*U-2*x if i==0 else e*U-x)
    return N*channels[0], N*N*(channels[2]-channels[1])/2
for N in map(int,sys.argv[1:]):
    print(N,check(N),flush=True)
