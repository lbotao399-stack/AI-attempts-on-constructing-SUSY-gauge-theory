"""True finite periodic scalar Green, compressed/lift mass-profile form tests.
Exact rational quarter-mode lattice and independent cyclic recurrence; no dynamics simulation."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod
import hashlib

here=Path(__file__).resolve().parent
for n,sha in [('form_score129.md','7f630b3ed6b99ca34f00316c66350e5af64b871c'),('lift_score129.md','ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671')]:
    b=(here/n).read_bytes();assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==sha

def periodic_recurrence():
    checks=0
    for q in [F(1,10),F(1,3),F(1,2),F(3,4),F(8,9)]:
        a=(1-q)**2/(2*q);sinh=(1-q*q)/(2*q)
        for N in range(2,22):
            g=[(q**t+q**(N-t))/((1-q**N)*sinh) for t in range(N)]
            for t in range(N):
                assert (1+a)*g[t]-(g[t-1]+g[(t+1)%N])/2==(t==0)
                assert g[t]==g[(-t)%N] and g[t]>0
                checks+=1
    return checks

def fixtures(N,beta):
    # N=2,4 gives rational real Fourier multipliers: imaginary terms cancel by k<->-k.
    cz=lambda j:(1,0,-1,0)[(4*j//N)%4]
    S=list(product(range(N),repeat=3));L=[(*s,t) for s in S for t in range(N)]
    energy={k:sum(1-cz(i) for i in k) for k in L}
    inv={v:1/(F(1,beta)+v) for v in range(9)}
    G={}
    for x in L:
        acc=Counter()
        for k in L:acc[energy[k]]+=cz(sum(i*j for i,j in zip(x,k)))
        G[x]=sum(v*inv[e] for e,v in acc.items())/len(L)
        assert G[x]>=0
    R=[sum(G[(*z,t)]**2 for z in S) for t in range(N)]
    for t in range(N):
        partial=sum((sum(cz(j*t)*inv[energy[(*p,j)]] for j in range(N))/N)**2 for p in S)/len(S)
        assert R[t]==partial and R[t]<=R[0]
    cnt=0
    for idx,T in enumerate([set([0]),set([0,N//2]),set(range(N)),set(range(max(1,N-1)))]):
        row=max(sum(R[(t-u)%N] for u in T) for t in T)
        for seed in [1,2,3]:
            roster=[x for x in L if x[3] in T]
            h={x:((x[0]+2*x[1]+3*x[2]+4*x[3]+seed)**2+seed*x[0])%7-3 for x in roster}
            for x in roster:
                # Independent evaluation of the full boundary amplitude.
                assert sum(G[tuple((aa-bb)%N for aa,bb in zip(x,y))]**2 for y in roster)==sum(R[(x[3]-u)%N] for u in T)
                break
            # Efficient exact quadratic sum by collecting weights at displacement.
            weights=Counter()
            for x in roster:
                for y in roster:weights[tuple((aa-bb)%N for aa,bb in zip(x,y))]+=abs(h[x]*h[y])
            form=sum(v*G[d]**2 for d,v in weights.items())
            assert form<=row*sum(v*v for v in h.values())
            cnt+=1
    return N,cnt

if __name__=='__main__':
    a=periodic_recurrence();b=c=0
    for N in [2,4]:
        for beta in [1,3,9]:
            i,j=fixtures(N,beta);b+=i;c+=j
    print(f'PASS: 2 frozen same-round form pins, {a} rational periodic one-dimensional massive Green recurrences including wrap and antipode, {b} four-dimensional temporal-slice Parseval identities and {c} full spatial-profile support/Schur tests.')
