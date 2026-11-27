from fractions import Fraction as F
for n in (2,3,4,5,8,9,16):
    M=n//2
    C=[F(0)]*n
    for j in range(M):
        C[j]=(-1 if j%2 else 1)*F(j+1,2*j+3)
        C[-j-1]=-C[j]
    assert sum(C)==0
    p=[F(0)]
    for c in C:p.append(p[-1]+c)
    assert p[-1]==0
    p=[v-p[M] for v in p[:-1]]
    assert all(p[-j]==p[j] for j in range(n))
    assert all(p[j]==-sum(C[j:M]) for j in range(M+1))
    w=[F((3*j+4)%5,6) for j in range(n)]
    raw=sum(w[j]*C[j] for j in range(n))
    assert raw==-sum((w[j]-w[j-1])*p[j] for j in range(n))
    assert raw==sum((w[j]-w[-j-1])*C[j] for j in range(M))
    d=[min(j,n-j) for j in range(n)]
    for P in (0,1,2,4):
        wr=[(1+v)**P for v in d]
        assert all(wr[-j-1]-wr[j]==(j+2)**P-(j+1)**P for j in range(M))
        assert all(wr[-j-1]-wr[j]<=P*(j+2)**(P-1) for j in range(M))
        legal=[wr[j]*(1 if C[j]>=0 else -1) for j in range(n)]
        assert sum(a*c for a,c in zip(legal,C))==sum(a*abs(c) for a,c in zip(wr,C))
print("exact odd/even periodic Abel residual, radial one-power gain, unrestricted direction saturation verified")
