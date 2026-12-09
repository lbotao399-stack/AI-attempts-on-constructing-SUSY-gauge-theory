"""R104 finite exact checks; no claim these matrices simulate Wilson dynamics."""
from fractions import Fraction as Q
from itertools import product
from math import prod

def matchings(v):
    if not v:
        yield ()
        return
    a, *w = v
    for k, b in enumerate(w):
        for rest in matchings(w[:k]+w[k+1:]):
            yield ((a,b),)+rest

count=0
for n,m in [(1,1),(1,3),(3,3),(3,5),(5,5)]:
    for M in matchings(list(range(n+m))):
        assert any((a<n)!=(b<n) for a,b in M)
        count+=1
for n,m,oddcut in [(2,2,1),(2,4,1),(4,4,3),(6,4,3)]:
    for M in matchings(list(range(n+m))):
        timecross=any((a<n)!=(b<n) for a,b in M)
        spacecross=any(a<n and b<n and ((a<oddcut)!=(b<oddcut)) for a,b in M)
        assert timecross or spacecross
        count+=1
# Control: the local pocket containing two slots can internally contract.
assert ((0,1),(2,3)) in tuple(matchings(list(range(4))))

d=5
roots=[Q(3),Q(2),Q(2),Q(1),Q(1,2)]
lam=[x*x for x in roots]
par=[1,1,-1,-1,1]
A=[[Q(((i+j+2)*3)%7-2,5) if par[i]==par[j] else Q(0) for i in range(d)] for j in range(d)]
B=[[Q((i+2*j+1)%5-1,4) if par[i]!=par[j] else Q(0) for i in range(d)] for j in range(d)]
G=[[Q((i+j+3)%5-1,3) if par[i]==par[j] else Q(0) for i in range(d)] for j in range(d)]
pairs=list(product(range(d),repeat=2))
spect=0
for N in [12,16,22]:
    Z=sum(l**N for l in lam)
    w=[l**N/Z for l in lam]
    eps=sum(p for p,v in zip(w,par) if v<0)
    super_z=sum(v*l**N for v,l in zip(par,lam))
    assert (1-super_z/Z)/2 == eps
    for low in [Q(1),Q(3,4),Q(1,3),Q(1,10)]:
        window=[(i,j) for i,j in pairs if low<=lam[j]/lam[i]<=1]
        # Each selected matrix entry is indexed by column i and row j.
        OA=sum(w[i]*A[j][i]**2 for i,j in window if par[i]<0)
        maxcol_A=max(sum(A[j][i]**2 for j in range(d)) for i in range(d))
        assert OA<=eps*maxcol_A
        ob=sum(w[i]*B[j][i]**2 for i,j in window)
        maxcol_B=max(sum(B[j][i]**2 for j in range(d)) for i in range(d))
        maxrow_B=max(sum(B[j][i]**2 for i in range(d)) for j in range(d))
        assert ob<=eps*(maxcol_B+maxrow_B/low**N)
        for L in [1,3,5]:
            for t in range(L,N-L+1):
                qr=[[roots[i]**L*roots[j]**L*G[j][i] for i in range(d)] for j in range(d)]
                ms=[[roots[i]**L*roots[j]**L*A[j][i] for i in range(d)] for j in range(d)]
                open_clock=sum(lam[j]**(t-L)*lam[i]**(N-t-L)*(ms[j][i]-qr[j][i])**2/Z for i,j in pairs)
                full_clock=sum(w[i]*(lam[j]/lam[i])**t*(A[j][i]-G[j][i])**2 for i,j in pairs)
                assert open_clock==full_clock
                def mixed(x,y):
                    return sum(w[i]*(lam[j]/lam[i])**t*x[j][i]*y[j][i] for i,j in pairs)
                assert full_clock==mixed(A,A)-mixed(A,G)-mixed(G,A)+mixed(G,G)
                sharp=sum(w[i]*(A[j][i]-G[j][i])**2 for i,j in window)
                assert sharp*low**t<=open_clock
                spect+=1
        for i,j in window:
            r=lam[j]/lam[i]
            if r<1:
                assert sum(r**t+r**(N-t) for t in range(N))==(1+r)*(1-r**N)/(1-r)<=2*N
            else:
                assert sum(r**t for t in range(N))==N
# Negative control: arbitrarily weak odd thermal population does not bound
# a genuine even-to-even mass clock. A finite algebra check only.
for N in (12,24,40):
    v=[Q(1),Q(N-1,N),Q(1,3)]
    Z=sum(x**N for x in v)
    eps=v[2]**N/Z
    even_forward=1/Z # |A_10|=1, r=1-1/N
    assert eps < Q(1,10000) and even_forward>Q(1,2)
print(f"PASS: {count} Wick matchings; {spect} rational padded clocks with sharp masks, "
      "matrix source cancellation, parity/seam/DC and forward-row checks; negative controls.")
