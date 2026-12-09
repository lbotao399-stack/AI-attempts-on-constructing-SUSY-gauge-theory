"""Exact finite ordered matrix identities and rational scale/moment checks
for R96 endpoint variant. Does not verify Gibbs law, infinite-volume
estimates, or the actual Wilson covariant spectrum.
"""
from fractions import Fraction as F
from random import Random


def diag(x):
    return [[v if i == j else F(0) for j in range(len(x))] for i, v in enumerate(x)]


def trans(a):
    return list(map(list, zip(*a)))


def mm(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]


def add(a,b,m=1):
    return [[x+m*y for x,y in zip(r,s)] for r,s in zip(a,b)]


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def hs2(a):
    return sum(x*x for r in a for x in r)


def orth(n,rng):
    q=diag([F(1)]*n)
    for _ in range(n*3):
        i,j=rng.sample(range(n),2)
        t=F(rng.randrange(1,6),rng.randrange(1,8))
        c,s=(1-t*t)/(1+t*t),2*t/(1+t*t)
        # Left Givens rotations.
        a,b=q[i],q[j]
        q[i]=[c*x-s*y for x,y in zip(a,b)]
        q[j]=[s*x+c*y for x,y in zip(a,b)]
    assert mm(q,trans(q))==diag([F(1)]*n)
    return q


def simulate(seed):
    rng=Random(seed)
    n,k=7,4
    q=orth(n,rng)
    # Negative and positive spectrum in each band; no zero eigenvalues
    # on the common good gate. No chirality commutation assumed.
    lam=[F(1,8),F(-3,16),F(-1,4),F(3,8),F(1,2),F(-3,4),F(1)]
    def spectral(b):
        return mm(mm(q,diag(b)),trans(q))
    h=spectral(lam)
    hi=spectral([1/v for v in lam])
    e=[r[:k] for r in diag([F(1)]*n)]
    # A deterministic Hermitian free-column H0^-1 E. Only its uniform
    # Hilbert–Schmidt bound enters the analytic estimate.
    q0=orth(n,rng)
    g=mm(mm(mm(q0,diag([F(-1)**i*F(i+1,n) for i in range(n)])),trans(q0)),e)
    y=add(mm(h,g),e,-1)
    o=diag([F(1),F(1),F(-1),F(-1)])
    assert mm(o,o)==diag([F(1)]*k)
    full=mm(mm(mm(trans(y),hi),y),o)
    total=[[F(0)]*k for _ in range(k)]
    count=0
    noncommuting=False
    for members in ([0,1],[2,3],[4,5],[6]):
        p=spectral([F(int(j in members)) for j in range(n)])
        inv=spectral([1/val if j in members else F(0) for j,val in enumerate(lam)])
        ys,gs,es=(mm(p,a) for a in (y,g,e))
        assert mm(inv,h)==p and mm(p,h)==mm(h,p)
        assert ys==add(mm(h,gs),es,-1)
        raw=mm(mm(trans(ys),inv),ys)
        noncommuting |= mm(raw,o)!=mm(o,raw)
        lhs=mm(raw,o)
        rhs=add(mm(mm(trans(ys),gs),o),mm(mm(mm(trans(ys),inv),es),o),-1)
        assert lhs==rhs
        # Independently use the candidate's left-slot substitution:
        left=add(mm(mm(trans(gs),ys),o),mm(mm(mm(trans(es),inv),ys),o),-1)
        assert lhs==left
        # |tr(Y† G O)|≤||Y||HS ||G||HS, and same for inverse term.
        # No floating point square roots.
        a=tr(mm(mm(trans(ys),gs),o))
        b=tr(mm(mm(mm(trans(ys),inv),es),o))
        assert a*a<=hs2(ys)*hs2(gs)
        assert b*b<=hs2(ys)*hs2(mm(inv,es))
        aa=tr(mm(mm(trans(gs),ys),o))
        bb=tr(mm(mm(mm(trans(es),inv),ys),o))
        assert aa*aa<=hs2(ys)*hs2(gs)
        assert bb*bb<=hs2(ys)*hs2(mm(inv,es))
        s=min(abs(lam[j]) for j in members)
        assert hs2(mm(inv,es))*s*s<=hs2(es)
        assert tr(lhs)**2*s*s<=hs2(ys)**2
        total=add(total,lhs)
        for j in range(n):
            if j in members: continue
            pp=spectral([F(int(i==j)) for i in range(n)])
            assert hs2(mm(mm(mm(mm(trans(ys),hi),pp),y),o))==0
            count+=1
    assert full==total and noncommuting
    return count


def holder_checks():
    rng=Random(9606)
    for _ in range(500):
        n=rng.randrange(2,20)
        a,b=[[F(rng.randrange(0,30)) for j in range(n)] for _ in range(2)]
        lhs=sum(x*x*y*y for x,y in zip(a,b))/n
        assert lhs**3 <= (sum(x**6 for x in a)/n)*(sum(y**3 for y in b)/n)**2


def geometric_checks():
    # Clear all rational powers using dyadic bands spaced by 12 halvings.
    for n in range(1,31):
        beta=F(2)**(20*n)
        S=F(2)**(-12*n)
        budget=F(2)**(-11*n)
        assert Qpower(beta,F(-1,2))*Qpower(S,F(1,12))==budget
        assert Qpower(beta,-1)*Qpower(S,F(-3,4))==budget
        low=sum(Qpower(beta,F(-1,2))*Qpower(S*F(2)**(-12*j),F(1,12)) for j in range(1,n+1))
        high=sum(Qpower(beta,-1)*Qpower(S*F(2)**(12*j),F(-3,4)) for j in range(n+1))
        assert low <= budget and high <= budget/(1-F(1,512))


def general_checks():
    for k in range(150,300):
        p=F(k,100)
        t=1/(1/p-F(1,3))
        u,v=1/(2*t),1-1/(2*p)
        assert u>0 and v>0 and u+v==F(5,6)
        assert F(1,2)+F(3,5)*u == 1-F(3,5)*v == F(2,5)+F(3,10)/p


def Qpower(a,p):
    # Here a is an exact positive integer power of two.
    power=(a.numerator.bit_length()-1)-(a.denominator.bit_length()-1)
    assert F(2)**power==a
    z=power*p
    assert F(z).denominator==1
    return F(2)**int(z)


if __name__=='__main__':
    crosses=sum(simulate(9600+j) for j in range(24))
    holder_checks()
    geometric_checks()
    general_checks()
    print(f'24 rational Hermitian matrix replays; {crosses} vanishing cross-band terms; '
          '500 exact finite Hölder inequalities; 30 cutoff/geometric split checks; 150 general-p exponents: PASS')
