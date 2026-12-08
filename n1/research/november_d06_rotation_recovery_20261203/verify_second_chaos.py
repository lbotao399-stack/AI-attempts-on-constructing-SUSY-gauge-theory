"""Exact finite Gaussian comparator checks, not an actual Wilson law."""
from sympy import Matrix, Rational as F, eye, zeros, kronecker_product as kron
from random import Random
from itertools import product

rng = Random(802026)
count = dict(charts=0,projectors=0,noncommuting=0,wick=0,
             tensor_gram=0,overlap=0,domination=0,resolvent=0,
             inverse_sandwich=0,scalar=0)

def psd(M):
    """Exact Schur elimination certificate; zero pivots require zero row."""
    assert M == M.T
    M = M.copy()
    while M.rows:
        a = M[0,0]
        if a < 0:
            return False
        if M.rows == 1:
            return True
        v = M[1:,0]
        if a == 0:
            if v != zeros(M.rows-1,1):
                return False
            M = M[1:,1:]
        else:
            M = M[1:,1:]-v*v.T/a
    return True

for n in (3,4,5):
    for trial in range(3):
        # Arbitrary SPD finite precision with actual nonproduct Gaussian.
        L = eye(n)*F(1+trial,2)
        for i in range(n-1):
            w = F(1+rng.randrange(4), 2+rng.randrange(5))
            L[i,i]+=w; L[i+1,i+1]+=w
            L[i,i+1]-=w; L[i+1,i]-=w
        Cov = L.inv()
        assert psd(L) and L.det()>0
        assert Cov[0,1] != 0
        I=eye(n); J=eye(n*n); metric=kron(Cov,Cov)
        # Two independent-set parallel updates, plus one overlapping block;
        # third block need not commute with either of the first two.
        blocks=[list(range(0,n,2)),list(range(1,n,2)),[0,1]]
        weights=[F(1,4),F(1,3),F(5,12)]
        assert sum(weights)==1
        P=[]; Q=[]; D=[]
        for S in blocks:
            E=I[:,S]
            Gamma = E*L.extract(S,S).inv()*E.T
            q=L*Gamma; p=I-q
            # Q=L*Gamma is similar to L^(1/2) Gamma L^(1/2).
            assert p*p==p and q*q==q and p*q==zeros(n)
            assert p.T*Cov==Cov*p and q.T*Cov==Cov*q
            assert psd(Cov*q) and psd(Cov*p)
            assert Cov - p.T*Cov*p == Gamma
            for s in S:
                assert p[s,:] == zeros(1,n)
            P.append(p); Q.append(q); D.append(Gamma)
            count['projectors']+=1
            # E[z^T H z-Tr(H Cov)|z_reads] is the Wick quadratic
            # with coefficient p H p^T; the full constant contact matches.
            for _ in range(4):
                H=Matrix(n,n,[rng.randrange(-3,4) for _ in range(n*n)])
                H=H+H.T
                new=p*H*p.T
                assert (H*Gamma).trace()-(H*Cov).trace()==-(new*Cov).trace()
                # Row/column vectorization of tensor action on symmetric H.
                v=Matrix(list(H))
                assert kron(p,p)*v==Matrix(list(new))
                count['wick']+=1
            pp=kron(p,p); qq=kron(q,q)
            assert (metric*pp).T==metric*pp and pp*pp==pp
            assert psd(metric*pp) and psd(metric*qq)
            count['tensor_gram']+=2
        assert any(P[i]*P[j]!=P[j]*P[i] for i in range(3) for j in range(i))
        count['noncommuting']+=1
        def avg(ms):
            return sum((w*m for w,m in zip(weights,ms)),zeros(*ms[0].shape))
        R=avg(Q); Dbar=avg(D)
        assert R==L*Dbar
        A2=J-avg([kron(p,p) for p in P])
        B=kron(R,I)+kron(I,R)
        C=avg([kron(q,q) for q in Q])
        R2=kron(R,R)
        assert A2==B-C
        assert B-2*C==avg([kron(q,p)+kron(p,q) for q,p in zip(Q,P)])
        assert psd(metric*C) and psd(metric*(B-2*C))
        assert psd(metric*(A2-B/2)) and psd(metric*(B-A2))
        assert B.det()!=0 and A2.det()!=0
        count['overlap']+=4
        # b2=max 1/w: domination of each Q_j by b2 R.
        # Tensor factorization C<=b2^2 R⊗R with no commutation across blocks.
        b2=max(1/w for w in weights)
        for q in Q:
            assert psd(Cov*(b2*R-q))
            assert psd(metric*(b2**2*R2-kron(q,q)))
            count['domination']+=2
        assert psd(metric*(b2**2*R2-C))
        count['domination']+=1
        Binv=B.inv(); Ainv=A2.inv()
        assert Ainv==Binv+Binv*C*Ainv
        assert Ainv==Binv+Binv*C*Binv+Binv*C*Ainv*C*Binv
        count['resolvent']+=2
        # Squared operator norm <= b2^4/8 from spectral factors:
        # ||B^-1 sqrt(R⊗R)|| <= 1/2,
        # ||sqrt(R⊗R) B^-1/2|| <= 1/sqrt(2).
        # No irrational matrix root needed in testing:
        # T*T <= (b2^4/8) B after removing right B^-1/2.
        assert psd(metric*(b2**4*B/8-C*Binv**2*C))
        count['inverse_sandwich']+=1
        count['charts']+=1

for a,b in product(range(21),repeat=2):
    if a+b==0:
        continue
    x=F(a,10); y=F(b,10)
    # squared nonnegative sqrt-product estimate and harmonic-product bound.
    assert 4*x*y<=(x+y)**2
    assert x*y/(x+y)<=max(x,y)/2
    count['scalar']+=2
print('PASS exact Gaussian second chaos:',count)

# Root supplementary exact controls: the *translation-averaged* separated
# active intervals from the proof, with periodic massive nearest-neighbor L.
# One dimension checks the conditional factorization and commutation algebra;
# the analytic proof supplies the four-dimensional Dirichlet and shell estimates.
root_count = dict(periodic_charts=0, projections=0, factorization=0,
                  scalar_shell=0)
for n, b in ((6, 1), (6, 2), (7, 2), (9, 1)):
    I=eye(n)
    L=I*F(1,n*n)
    for x in range(n):
        v=I[:,x]-I[:,(x+1)%n]
        L+=v*v.T
    D=[]
    initial=[x for j in range(n//(3*b)) for x in
             range(3*b*j+b,3*b*j+2*b)]
    assert initial
    cover=zeros(n)
    for shift in range(n):
        inds=[(x+shift)%n for x in initial]
        J=I[:,inds]
        Dir=J.T*L*J
        dg=J*Dir.inv()*J.T
        assert dg*L*dg==dg
        assert psd(dg-J*J.T/17)
        assert psd(4*b*b*I-dg)
        D.append(dg)
        cover+=J*J.T
        root_count['projections']+=3
    Da=sum(D,zeros(n))/n
    A1=L*Da
    assert cover==len(initial)*I
    assert A1*L==L*A1
    assert psd(Da-F(len(initial),17*n)*I)
    root_count['periodic_charts']+=3
    C=sum([kron(L*d,L*d) for d in D],zeros(n*n))/n
    D2=sum([kron(d,d) for d in D],zeros(n*n))/n
    assert C==kron(L,L)*D2
    assert psd(16*b**4*eye(n*n)-D2)
    root_count['factorization']+=2
# Integer (max-norm shell) count used in d=4 and the marginal comparison.
for j in range(1,121):
    shell=(2*j+1)**4-(2*j-1)**4
    assert shell <= 128*(j+1)**3
    assert F(shell,(1+j*j)**2) <= F(128,j)
    assert F(shell,1+j*j) <= 128*(j+1)
    root_count['scalar_shell']+=3
print("PASS root periodic and shell receipts:", root_count)
