"""Check boundary-phase and image conventions used in the flat toron proof."""
import itertools
import mpmath as m
m.mp.dps = 75
momenta = [(0,0,0), (m.mpf(".07"),m.mpf(".12"),m.mpf(".04")),
           (m.mpf(".8"),m.mpf(".2"),m.mpf("1.1"))]
done = 0
for N,p,phase in itertools.product((18,36,72),momenta,(0,m.pi,m.pi+m.mpf(".718"))):
    u = [1-m.cos(x) for x in p]
    a = m.mpf(".5")+sum(u)
    S = sum(m.sin(x)**2 for x in p)
    Delta = m.sqrt(((a-1)**2+S)*((a+1)**2+S))
    rho = 2*a/(a*a+1+S+Delta)
    q = rho**N
    for l in (0,1,2,N//3-1,N//3,N//3+1):
        ks = [(2*m.pi*j+phase)/N for j in range(N)]
        direct = sum(m.exp(1j*k*l)/(a*a+1+S-2*a*m.cos(k)) for k in ks)/N
        L = (rho**l/(1-q*m.exp(-1j*phase))+
             rho**(N-l)*m.exp(1j*phase)/(1-q*m.exp(1j*phase)))/Delta
        assert abs(direct-L)<m.mpf("1e-67"), (N,p,phase,l,direct,L)
        assert abs(L-rho**l/Delta) <= (
            (rho**l*q+rho**(N-l))/(Delta*(1-q))
        )*(1+m.mpf("1e-40"))
        done += 1
print(f"{done} boundary-phase image and winding-envelope comparisons")
