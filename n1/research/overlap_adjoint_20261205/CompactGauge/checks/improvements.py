"""Integer multiples of the improvement equations on all independent first jets."""
from itertools import combinations, permutations, product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from channels import axes as A, gamma, c
from matrix import mul, scale, add, sub, parity

B=scale(c,-1)
G=[mul(x,B) for x in gamma]
W=(0,1)
def levi(m,n,i,j):
    return parity((m,n,i,j)) if len(set((m,n,i,j)))==4 else 0


def check(sign):
    I,J=((0,1),(2,3)) if sign==1 else ((2,3),(0,1))
    t=[sub(x,I,J) for x in G]
    e=sub(B,I,I)
    def u(mu,b,d):
        return t[mu][b][d].conjugate()
    for m,n in product(A,repeat=2):
        assert sum(u(m,b,d)*t[n][b][d] for b,d in product(W,repeat=2))==2*(m==n)
    def curl(z,m,n,dual):
        return 2*(z[n,m]-(m==n)*sum(z[i,i] for i in A))+dual*sum(
            levi(m,n,i,j)*z[i,j] for i,j in product(A,repeat=2))
    def delta(dual):
        count=0
        for i,j in product(A,repeat=2):
            z={(m,n):int((i,j)==(m,n)) for m,n in product(A,repeat=2)}
            x={(m,n):curl(z,m,n,dual) for m,n in z}
            val=sum(x[m,m] for m in A)
            for d,k in product(W,repeat=2):
                v=sum((t[m][0][d]*t[n][1][k]-t[m][1][d]*t[n][0][k])*
                    (4*x[m,n]-(m==n)*val) for m,n in x)
                count+=v!=0
        return count
    assert delta(sign)==0 and delta(-sign)>0
    spin={(m,n):sub(mul(gamma[m],gamma[n]),I,I) if m!=n else [[0]*2 for _ in W]
          for m,n in product(A,repeat=2)}
    count=0
    for l0,m0,a0 in product(A,A,W):
        if l0==m0==3:
            continue
        z={(l,m,a):int((l,m,a)==(l0,m0,a0))-int(l==m==3 and l0==m0 and a==a0)
           for l,m,a in product(A,A,W)}
        assert all(sum(z[m,m,a] for m in A)==0 for a in W)
        h={(l,d):sum(e[a][b]*t[m][b][d]*z[l,m,a] for a,b,m in product(W,W,A))
           for l,d in product(A,W)}
        for g in W:
            qr={(l,m):3*z[l,m,g]-sum(u(m,b,d)*e[g][b]*h[l,d]
                      for b,d in product(W,repeat=2)) for l,m in product(A,repeat=2)}
            p={(m,a,k):6*sum(t[l][g][k]*z[l,m,a] for l in A)
                   -sum(u(m,b,d)*(e[a][b]*t[l][g][d]+e[g][b]*t[l][a][d])*h[l,k]
                        for l,b,d in product(A,W,W)) for m,a,k in product(A,W,W)}
            for m,n in product(A,repeat=2):
                left=sum(u(n,a,k)*p[m,a,k] for a,k in product(W,repeat=2))-curl(qr,m,n,sign)
                right=-3*sum(spin[m,l][g][a]*z[l,n,a]+spin[n,l][g][a]*z[l,m,a]
                             for l,a in product(A,W))
                assert left==right
                count+=1
    assert count==30*2*16
    return count


if __name__=='__main__':
    print(sum(check(s) for s in (-1,1)), "scaled tensor identities, both wrong dual signs rejected")
