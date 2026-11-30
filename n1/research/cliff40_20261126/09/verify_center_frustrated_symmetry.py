"""Exact center sign/cover covariance/holonomy controls.
Q8 fixtures test noncommutative algebra only; physical Haar SU2 and actual
branch covariance are the source-pinned analytic proof, not this toy law.
"""
from fractions import Fraction as F
from itertools import product, combinations
from functools import reduce
from random import Random

I=(1,0,0,0); M=(-1,0,0,0)
def mul(a,b):
    x,y,z,w=a;t,u,v,s=b
    return (x*t-y*u-z*v-w*s,x*u+y*t+z*s-w*v,
            x*v-y*s+z*t+w*u,x*s+y*v-z*u+w*t)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def scale(s,a):return tuple(s*x for x in a)
def prod(xs):return reduce(mul,xs,I)
def center(s):return scale(s,I)
def price(a):return 1-a[0]
Q8=[tuple(s*int(i==j) for j in range(4)) for i in range(4) for s in [-1,1]]
rng=Random(143208)

Ngeom=Ncover=Nalg=Nloops=0
for n in [4,8,12]:
    def target(x1,x2,mu):
        return (-1)**(x2*(1+(x1==0))) if mu==1 else 1
    def chi(x1,mu):
        return -1 if (mu==1 and x1!=0) else 1
    count=0
    for x1,x2 in product(range(n),repeat=2):
        y2=(x2+1)%n
        assert chi(x1,1)*target(x1,y2,1)==target(x1,x2,1)
        p=target(x1,x2,1)*target(x1,y2,1)
        assert p==chi(x1,1)
        count+=p==-1
        # same physical noise price after target symmetry, even for any Q8 predictor
        q=rng.choice(Q8)
        newq=scale(chi(x1,1),q)
        assert price(mul(center(target(x1,x2,1)),inv(newq))) == price(mul(center(target(x1,y2,1)),inv(q)))
        Ngeom+=1
    # transverse coordinates give factor n² in actual four-dimensional count
    assert count==(n-1)*n
    assert F(count*n*n,n**4)==1-F(1,n)
    assert prod(center(chi(x,1)) for x in range(n))==M
    for L in [3,5,7]:
        N=n*L
        def zeta(x,mu):
            x=x%N
            return chi(x//L,mu) if x%L==0 and mu==1 else 1
        assert prod(center(zeta(x,1)) for x in range(N))==M
        # Coarse transport root-to-root, in all translated lifts. lambda is
        # a cover potential, NOT a periodic gauge.
        lam={0:1}
        for x in range(3*N+1):lam[x+1]=lam[x]*zeta(x,1)
        for x in range(-1,-3*N-1,-1):lam[x]=lam[x+1]*zeta(x,1)
        for X in range(-n,2*n):
            o=L*X;op=o+L
            assert lam[o]*lam[op]==chi(X%n,1)
            assert prod(center(zeta(o+j,1)) for j in range(L))==center(chi(X%n,1))
            assert lam[o]*lam[o+N] == -1
            # arbitrary same-label frame values and connector segment: the
            # pointwise normalized cover-frame multipliers cancel exactly.
            for _ in range(8):
                j=rng.randint(-L,L)
                h,hp,t=[rng.choice(Q8) for _ in range(3)]
                left=scale(lam[o]*lam[o+j],h)
                right=scale(lam[op]*lam[op+j],hp)
                seg=scale(lam[o+j]*lam[op+j],t)
                old=prod([h,t,inv(hp)])
                new=prod([left,seg,inv(right)])
                assert new==scale(chi(X%n,1),old)
                # shifting a canonical root lift by one period adds only a
                # common center sign; normalization cancels it.
                assert lam[o]*lam[o+j]==lam[o+N]*lam[o+j+N]
                Ncover+=1
        # each fine plaquette sees either no center sign or two identical
        # signs, including the periodic seam. Q8 verifies ordered product.
        for x in range(N):
            for a,b in combinations(range(1,5),2):
                signs=(zeta(x,a),zeta(x+(a==1),b),
                       zeta(x+(b==1),a),zeta(x,b))
                assert prod(center(s) for s in signs)==I
                q=[rng.choice(Q8) for _ in range(4)]
                old=prod([q[0],q[1],inv(q[2]),inv(q[3])])
                new=prod([scale(signs[0],q[0]),scale(signs[1],q[1]),
                          inv(scale(signs[2],q[2])),inv(scale(signs[3],q[3]))])
                assert old==new
                Nalg+=1
        # Random transverse line family; translation permutes the lines.
        # On the actual lattice the full family is all (x2,x3,x0); here
        # one representative pair (x3,x0) suffices for the ordered algebra.
        lines=[[rng.choice(Q8) for _ in range(N)] for _ in range(N)]
        avg=F(sum(prod(line)[0] for line in lines),N)
        transformed=[[scale(zeta(x,1),q) for x,q in enumerate(lines[(j+L)%N])]
                     for j in range(N)]
        avg2=F(sum(prod(line)[0] for line in transformed),N)
        assert avg2==-avg
        # Set exactly one link per line to force the entire holonomy sign.
        for sign in [-1,1]:
            values=[]
            for line in lines:
                x=rng.randrange(N)
                a=prod(line[:x]);b=prod(line[x+1:])
                forced=mul(mul(inv(a),center(sign)),inv(b))
                assert prod(line[:x]+[forced]+line[x+1:])==center(sign)
                values.append(prod(line[:x]+[forced]+line[x+1:])[0])
                Nloops+=1
            assert F(sum(values),N)==sign

print(f"PASS {Ngeom} center target and translation-noise checks; {Ncover} normalized cover-frame/connector checks; {Nalg} exact fine plaquette cocycle checks; {Nloops} opposite holonomy assignment checks")
print("Scope: nonlocal holonomy, finite algebra; no local mixing or actual phase assertion.")
