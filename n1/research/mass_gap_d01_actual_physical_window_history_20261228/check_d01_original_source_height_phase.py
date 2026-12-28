"""Exact exterior sign fixtures, not a continuum or native gauge test.
Use literal positive Berezin exponent + left eta source and the actual
center auxiliary exp(-chi C chi/2)/Pf(-C). No inverse at singular rank.
The primary proof is the rank-independent moving-eta sign argument.
"""
from fractions import Fraction as Q

def parity_cross(a,b):
    s=0
    while a:
        l=a & -a
        s^=(b & (l-1)).bit_count() & 1
        a-=l
    return -1 if s else 1

def add(*ps):
    r={}
    for p in ps:
        for m,x in p.items():
            r[m]=r.get(m,Q(0))+x
    return {m:x for m,x in r.items() if x}

def scale(p,x): return {m:z*x for m,z in p.items() if z*x}
def mul(p,q):
    r={}
    for a,x in p.items():
        for b,y in q.items():
            if a&b: continue
            m=a|b
            r[m]=r.get(m,Q(0))+x*y*parity_cross(a,b)
    return {m:x for m,x in r.items() if x}
ONE={0:Q(1)}
def gen(i):return {1<<i:Q(1)}
def pair(i,j,x):return scale(mul(gen(i),gen(j)),x)
def prod(ps):
    r=ONE
    for p in ps:r=mul(r,p)
    return r
def gauss(A,off):
    n=len(A)
    return prod(add(ONE,pair(off+i,off+j,A[i][j])) for i in range(n) for j in range(i+1,n) if A[i][j])
def matmul(A,B):
    return [[sum((A[i][k]*B[k][j] for k in range(len(B))),Q(0)) for j in range(len(B[0]))] for i in range(len(A))]
def zeros(n):return [[Q(0) for _ in range(n)] for _ in range(n)]
def fixture(singular):
    # Balanced chirality, four quaternionic pairs: plus,minus,plus,minus.
    # D first two pairs mixed, final pairs matched; optionally plus D=0.
    n=8; C=zeros(n); D=zeros(n); K=zeros(n)
    for p,sgn in enumerate([-1,1,-1,1]):
        C[2*p][2*p+1]=Q(sgn); C[2*p+1][2*p]=-Q(sgn)
    c,s=Q(3,5),Q(4,5)
    for i in range(2):
        D[i][i]=D[2+i][2+i]=c*c
        D[i][2+i]=c*s;D[2+i][i]=-c*s
        K[i][2+i]=-s/c;K[2+i][i]=s/c
    for i in [4,5,6,7]:
        D[i][i]=Q(0 if singular and i<6 else 1)
    A=matmul(C,D)
    assert all(A[i][j]==-A[j][i] for i in range(n) for j in range(n))
    KCinv=matmul(K,[[-v for v in row] for row in C]) # C^-1=-C
    return C,A,KCinv
def direct(C,A,rows,source):
    n=len(C); k=len(rows)
    lam=k;chi=k+n
    aux=[[-v for v in row] for row in C]
    G=mul(gauss(A,lam),gauss(aux,chi))
    auxnorm=gauss(aux,0)[(1<<n)-1]
    psi=[add(gen(lam+i),gen(chi+i)) for i in rows]
    if source:
        G=mul(G,prod(add(ONE,mul(gen(j),p)) for j,p in enumerate(psi)))
        target=(1<<(k+2*n))-1
    else:
        G=mul(prod(psi),G)
        target=((1<<(2*n))-1)<<k
    return G.get(target,Q(0))/auxnorm
def phase(k):
    p=prod(mul(gen(j),gen(k+j)) for j in range(k))
    return p.get((1<<(2*k))-1,Q(0))
def test():
    checks=0
    for k in [2,4]:
        assert phase(k)==(-1)**(k*(k-1)//2);checks+=1
    for singular in [False,True]:
        C,A,K=fixture(singular)
        for rows in [(0,3),(0,1,2,3),(4,5),(4,5,0,3),(4,0,5,3),(0,4,5,3)]:
            k=len(rows)
            W=direct(C,A,rows,True);F=direct(C,A,rows,False)
            assert W==Q((-1)**(k*(k-1)//2))*F;checks+=1
            # only last 0,1,2,3 represented the positive mixed height c=3/5
            h=rows[-1]
            if h>=4: continue
            rhs=Q(0)
            for i,r in enumerate(rows[:-1]):
                remainder=rows[:i]+rows[i+1:-1]
                # source-order last-column Pfaffian sign, even k
                rhs+=Q((-1)**i)*K[r][h]*direct(C,A,remainder,True)
            assert W==rhs,(singular,rows,W,rhs)
            checks+=1
        if singular:
            assert direct(C,A,(4,5),True)!=0
            assert direct(C,A,(4,5,0,3),True)!=0
            assert direct(C,A,(0,3),True)==0
            checks+=3
    print(f"PASS {checks} exact exterior phase/deletion checks, incl k=2,4 and nonzero singular saturation")
if __name__=="__main__":test()
