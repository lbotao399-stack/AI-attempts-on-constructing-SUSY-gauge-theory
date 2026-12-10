"""Exact checks for finite characters, AP rectangular geometry, power floor.
Not verification of the continuous gauge/Pfaffian estimates.
"""
from itertools import product
from fractions import Fraction as F
from hashlib import sha1
from pathlib import Path

# Signed quotient: (r+J,x) identified with (r,x+d), minus temporal
# spin sign; each x+N identified with x, minus spatial spin sign.
def step(v, i, d, J, N):
    y = list(v)
    y[i] += 1
    q, y[0] = divmod(y[0], J)
    sign = (-1)**(q % 2)
    for a in range(3):
        y[a+1] += q*d[a]
        h, y[a+1] = divmod(y[a+1], N)
        sign *= (-1)**(h % 2)
    return tuple(y), sign

for N,J in ((2,4),(4,6)):
    for s in range(3):
        for pair in product((0,1,N,2*N-1),repeat=2):
            d=list(pair); d.insert(s,0)
            for v in product(range(J),*(range(N) for _ in range(3))):
                for i,j in product(range(4),repeat=2):
                    a,sa=step(v,i,d,J,N); b,sb=step(a,j,d,J,N)
                    c,sc=step(v,j,d,J,N); e,se=step(c,i,d,J,N)
                    assert b==e and sa*sb==sc*se
                a,sa=v,1
                for _ in range(N):
                    a,b=step(a,s+1,d,J,N);sa*=b
                assert a==v and sa==-1
    chars = [k for k in product(range(2*N),repeat=3) if k[0]%2==k[1]%2==k[2]%2]
    assert len(chars)==2*N**3

# Exact all-power antipodal transfer: sum over all 8 labels is product.
for N in (2,4,8,16,64):
    s=F(N-1,N)
    for J in (1,2,3,N,2*N):
        for d in product((0,1),repeat=3):
            numerator=sum(s**(J*sum(k))*(-1)**sum(a*b for a,b in zip(d,k))
                          for k in product((0,1),repeat=3))
            rhs=F(1)
            for a in d: rhs *= 1+s**J*(-1)**a
            assert numerator==rhs>0
        Z=(1+s**J)**3
        p=sum(s**(J*sum(k)) for k in product((0,1),repeat=3) if k[0])/Z
        assert p==s**J/(1+s**J)
        if J==N: assert F(1,5)<=p<=F(1,3)
        for m in (1,2,4): assert 2**m*p==2**m*s**J/(1+s**J)

# Character comparison, exact transform of arbitrary testing probability
# on the eight characters of (Z/2)^3.
G=list(product(range(2),repeat=3))
for probs in ([F(n,36) for n in range(1,9)], [F(1,8)]*8, [F(1)]+[F(0)]*7):
    assert sum(probs)==1
    phi=[sum(p*(-1)**sum(a*b for a,b in zip(k,d)) for k,p in zip(G,probs)) for d in G]
    eps=max(F(0),-min(phi))
    for k,p in zip(G,probs):
        diff=sum(f*(1-(-1)**sum(a*b for a,b in zip(k,d))) for d,f in zip(G,phi))/len(G)
        assert diff==probs[0]-p and diff>=-2*eps

# Finite exact positive compact spectral trace bound.
for J in (2,4,10,32):
    l0=F(7,8); lmax=F(1)
    sector=[l0,F(1,2),F(1,3)]
    allspec=sector+[lmax,F(1,5)]
    mass=sum(x**J for x in sector)/sum(x**J for x in allspec)
    assert mass*sum(x**J for x in allspec)<=l0**(J-1)*sum(allspec)
    assert mass*lmax/sum(allspec)<=(l0/lmax)**(J-1)

print("exact AP rectangular quotient, full parity characters, all-power antipodal transfer, finite Fourier estimate, spectral power floor: PASS")
