from fractions import Fraction as F
from itertools import product,combinations
ns=(12,14,20,24,32,50,64,100)
roots=(F(1,1000),F(1,20),F(1,4),F(1,2),F(2,3),F(3,4),F(9,10),F(99,100),F(999,1000),F(999999,1000000))
rs=tuple(x*x for x in roots)
zs=list(combinations((F(1,4),F(1),F(2),F(4),F(9)),3))
nm=nclock=nearly=ndd=0
for N,r in product(ns,rs):
    d=[min(t,N-t) for t in range(N)]
    w=[t**6 if t>=3 else 0 for t in d]
    c=[w[(t+1)%N]+w[(t-1)%N]-2*w[t] for t in range(N)]
    M=N//2
    assert sum(c)==0
    assert c[M]<0
    for t in range(N):
        if d[t]<=1: assert c[t]==0
        elif t!=M:
            assert c[t]>0
            assert c[t]==(729 if d[t]==2 else 2638 if d[t]==3 else 30*d[t]**4+30*d[t]**2+2)
    G=[r**t+r**(N-t)+F(7) for t in range(N)]
    G[0]+=13
    lhs=sum(w[t]*(G[(t+1)%N]+G[(t-1)%N]-2*G[t]) for t in range(N))
    rhs=sum(c[t]*(G[t]-G[M]) for t in range(N) if t!=M)
    S=sum(w[t]*(r**t+r**(N-t)) for t in range(N))
    s=(1-r)**2/r
    assert lhs==rhs==s*S
    moment=sum(t**4*(G[t]-G[M]) for t in range(2,M))
    assert 0<moment and moment<=lhs<=200*moment
    nm+=1
    zroot=roots[rs.index(r)]
    for t in range(3,N-2):
        clock=(zroot**(t+1)-zroot**(t-1))**2+(zroot**(N-t-1)-zroot**(N-t+1))**2
        assert clock==G[t+1]+G[t-1]-2*G[t]
        nclock+=1
    chi=sum(G)
    for T in range(2,M):
        early=sum(t**4*(G[t]-G[M]) for t in range(2,T+1))
        assert 0<=early<=T**4*chi
        nearly+=1
    for P,Z in product((F(1),F(3),F(10)),zs):
        a=P/N
        nu=(1-r**N)*(1-r*r)/r
        values=[F(13)/(a*a)+nu/(a*a*(s+a*a*z)) for z in Z]
        DD=sum(values[i]/((Z[i]-Z[(i+1)%3])*(Z[i]-Z[(i+2)%3])) for i in range(3))
        assert DD==a*a*nu/((s+a*a*Z[0])*(s+a*a*Z[1])*(s+a*a*Z[2]))
        assert F(1,10**20)*a*a*lhs<=DD<=10**20*a*a*lhs
        ndd+=1
print('PASS',nm,nclock,nearly,ndd,'midpoint/clock/short window/divided-difference checks')
