"""Exact finite checks of the layer map, sector transport and tile argument."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from frame import hopping, subsets
from matrix import add, block, det, ident, kron, mul, scale, tr

eps = [[0,1],[-1,0]]
J = kron(ident(2),eps)
chir = kron([[1,0],[0,-1]],ident(2))
gamma = kron([[0,1],[1,0]],ident(2))
C = scale(mul(J,chir),-1)
R = mul(gamma,chir)
S = mul(C,gamma)


def channels():
    assert mul(J,R)==mul(R,J)==S and tr(R)==scale(R,-1)
    assert mul(tr(S),C,S)==scale(C,-1)
    assert mul(tr(R),J,R)==J
    pp = scale(add(ident(4),chir),Q(1,2))
    pm = add(ident(4),scale(pp,-1))
    # Theta_p X and Theta_p (a+J a*) on the two slots.
    assert mul(pp,J,R)==mul(S,pm)
    assert scale(mul(pm,R),-1)==mul(S,pp,J)
    assert scale(R,-1)==mul(S,J)
    # The exchanged term in the paired preparation, including (-i)^2.
    assert scale(mul(tr(R),pp,tr(J),R),-1)==mul(pm,J)
    for O in (ident(2),[[Q(3,5),Q(4,5)],[Q(4,5),Q(-3,5)]],eps):
        assert mul(O,tr(O))==ident(2)
        for s in (-1,1):
            p = scale(add(ident(4),scale(gamma,s)),Q(1,2))
            P = kron(p,ident(2))
            Rv = kron(mul(R,p),ident(2))
            # Sum the two field channels on each spin and each color pair.
            K = kron(ident(4),O)
            above = scale(mul(Rv,K,tr(P)),-1)
            below = scale(mul(P,tr(K),tr(Rv)),-1)
            wilson = kron(scale(mul(chir,p),s),O)
            assert above == wilson and below == tr(wilson)
            assert sum(t*t for row in above for t in row)==4
    for k,l in product(range(25),repeat=2):
        def phase(b):
            return (b+2*(b*(b-1)//2))%4
        assert phase(k)==k%2
        assert phase(k+l)==(phase(k)+phase(l)+2*k*l)%4
        assert (phase(k)+phase(l)+2*(k%2)*(l%2))%4==phase(k+l)
        assert (phase(k)+2*(k*(k-1)//2))%4==(k-phase(k)+phase(k))%4


def pairs():
    # Four paired lines, two sites. Every coefficient is computed twice,
    # once by expanding filled/empty alternatives and once by acting on
    # the occupied lines with the reversed removal and creation maps.
    def add_pair(state, i, create, coeff):
        order = [2*i+1,2*i] if create else [2*i,2*i+1]
        extra = state
        for h in order:
            extra = hopping(h,create,extra)
        out = state.copy()
        for k,v in extra.items():
            out[k]=out.get(k,0)+coeff*v
        return out
    plus = (0,1,4,5)
    ket = {plus:1}
    for i in range(4):
        ket = add_pair(ket,i,bool(i%2),1)
    assert len(ket)==16 and set(ket.values())=={1}
    for lambdas in product((-3,-2,-1,1,2,3),repeat=4):
        if sum(lambdas):
            continue
        # e^u = 2. Full one-body trace counts two slots on every line.
        left = {k:Q(2)**sum(lambdas[i//2] for i in k) for k in ket}
        pos = tuple(i for i in range(8) if lambdas[i//2]>0)
        right = {pos:Q(2)**sum(map(abs,lambdas))}
        for i,l in enumerate(lambdas):
            right = add_pair(right,i,l<0,Q(2)**(-2*abs(l)))
        assert left == right
    # Physical field reversal on the full two-site filled state.
    for word in subsets(4):
        for adj in product((0,1),repeat=len(word)):
            state = {plus:1}
            for i,c in reversed(list(zip(word,adj))):
                state = hopping(i,c,state)
            for i,c in zip(word,adj):
                state = hopping(i,not c,state)
            other = {plus:1}
            for i,c in reversed(list(zip(word,adj))):
                other = hopping(4+(i^2),not c,other)
            for i,c in zip(word,adj):
                other = hopping(4+(i^2),c,other)
            assert state==other


def cochains():
    # Q8, with two copies exchanged and one generator permutation on both.
    def times(g,h):
        a,i,j=g
        b,k,l=h
        return (a*b*(-1)**(j*k+i*k+j*l),(i+k)%2,(j+l)%2)
    def inv(g):
        a,i,j=g
        return (a*(-1)**(i+j+i*j),i,j)
    def turn(g):
        a,i,j=g
        return a*(-1)**(i*j),j,i
    def twisted(g):
        return turn(g[1]),turn(g[0])
    def mult(u,v):
        return tuple(times(x,y) for x,y in zip(u,v))
    def rev(g):
        return tuple(map(inv,g))
    def trace(g):
        return tuple(sorted(a*int(i==j==0) for a,i,j in g))
    group = list(product((-1,1),range(2),range(2)))
    for u,v in product(product(group,repeat=2),repeat=2):
        for c in product([(-1,0,0),(1,0,0)],repeat=2):
            left = mult(mult(c,twisted(u)),rev(v))
            right = mult(rev(u),twisted(mult(rev(c),v)))
            assert trace(left)==trace(right)
    # Temporal recursion on Z/3 with diagram transport on the last slice.
    for m in product(range(3), repeat=6):
        z=[0]
        for face in m[:-1]:
            z.append((z[-1]-face)%3)
        d=[(m[i]+z[i+1]-z[i])%3 for i in range(5)]
        assert not any(d)
        assert (m[-1]-z[0]-z[-1])%3 == sum(m)%3


def tiles():
    # Exhaust every slab word. The exact solution of the fair absorption
    # equations is unique since every word reaches a constant under heads.
    for n in (2,4,6,8,10):
        for w in product((0,1),repeat=n):
            def cut(word):
                def length(i):
                    return next((j for j in range(1,n) if
                                 word[(i+j)%n]!=word[i]),n)
                i=max(range(n),key=length)
                v=word[i:]+word[:i]
                a,b=v[:n//2],v[n//2:]
                return a+a[::-1],b[::-1]+b,length(i)
            f,g,h = cut(w)
            assert Q(sum(f)+sum(g),2*n)==Q(sum(w),n)
            assert cut(f)[2]>=min(n,2*h)
            for _ in range((n-1).bit_length()):
                f=cut(f)[0]
            assert len(set(f))==1
    for axes in product((2,4,6),repeat=4):
        size=1
        prob=Q(1)
        for p in axes:
            prob/=p
            size*=p
        assert size*prob==1
    assert 4-4*Q(19,20)-Q(4,5)-Q(1,25)==-Q(16,25)
    assert Q(19,20)*4*Q(2,3)==Q(38,15)>2
    assert Q(1,64)*2==Q(1,32)


if __name__=="__main__":
    channels()
    pairs()
    cochains()
    tiles()
    print("PASS Wilson cuts, graded phases, paired heat, twisted trace and 1364 slab words")
