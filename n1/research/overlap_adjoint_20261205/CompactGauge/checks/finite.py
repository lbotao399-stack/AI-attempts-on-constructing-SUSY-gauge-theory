"""Exact checks for locality, orientation and the source selection rule."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import add, block, det, ident, kron, mul, parity, pf, scale, sub, tr


def legendre():
    b0,b1 = Q(7071,10000),Q(7072,10000)
    assert b0*b0 < Q(1,2) < b1*b1
    for b in b0,b1:
        t = (7-b)/(7+b)
        assert t**133 <= Q(2,10**12) < t**132
    assert 49*Q(97,98)**3074 <= Q(1,10**12) < 49*Q(97,98)**3073
    for x,u in product([Q(i,4) for i in range(-4,5)],[Q(4,5),Q(9,11)]):
        p,r = Q(1),Q(0)
        v,dv = 0,0
        h = 1-2*u*x+u*u
        for k in range(140):
            v += u**k*p
            dv += k*u**k*p/u
            nxt = ((2*k+1)*x*p-k*r)/(k+1)
            assert (u-x)*v+h*dv==(k+1)*u**k*(u*p-nxt)
            assert (u*p-nxt)**2 <= h
            assert (1-u**(k+1))**2 <= h*v*v <= (1+u**(k+1))**2
            p,r = nxt,p
    chord = Q(1,60)
    for _ in range(4):
        chord = max(Q(1002,1000)*chord,chord+Q(358,100)*chord**2)
    assert chord < Q(1,40)


def exterior(m,f):
    # Direct expansion of exp(M/2 + source) in ordered exterior bits.
    n,q = len(m),len(f)
    poly = {0:1}
    terms = [(q+i,q+j,m[i][j]) for i,j in combinations(range(n),2)]
    terms += [(i,q+j,f[i][j]) for i,j in product(range(q),range(n))]
    for i,j,v in terms:
        if v == 0:
            continue
        pair = (1<<i)|(1<<j)
        for word,val in list(poly.items()):
            if word & pair:
                continue
            sign = (-1)**((word>>i).bit_count()+(word>>j).bit_count())
            poly[word|pair] = poly.get(word|pair,0)+v*sign*val
    return {k%(1<<q):v for k,v in poly.items() if k>>q==(1<<n)-1 and v}


def coefficients(m,f):
    n,q = len(m),len(f)
    out = {}
    for k in range(0,min(q,n)+1,2):
        for ids in combinations(range(q),k):
            v = 0
            for s in combinations(range(n),k):
                c = tuple(i for i in range(n) if i not in s)
                v += parity(s+c)*det(sub(f,ids,s))*pf(sub(m,c,c))
            if v:
                out[sum(1<<i for i in ids)] = (-1)**(k*(k-1)//2)*v
    return out


def spin_and_grassmann():
    i = ident(4)
    z = scale(i,0)
    e = [[0,1],[-1,0]]
    j = kron(ident(2),e)
    chir = kron([[1,0],[0,-1]],ident(2))
    c = scale(mul(j,chir),-1)
    assert pf(c)==-1 and mul(j,j)==scale(i,-1)
    pauli = [[[0,1],[1,0]],scale(e,-1j),[[1,0],[0,-1]]]
    gamma = [kron(pauli[1],s) for s in pauli]+[kron(pauli[0],ident(2))]
    assert mul(*gamma)==chir
    for g in gamma:
        assert mul(g,j)==mul(j,[[x.conjugate() for x in row] for row in g])
    # Half-overlap points from a rational unit circle, plus both index strata.
    for a,b in [(3,4),(0,5),(-3,4),(5,0),(-5,0)]:
        v = kron([[Q(a,5),Q(b,5)],[Q(-b,5),Q(a,5)]],ident(2))
        test_dirac(scale(add(i,v),Q(1,2)),i,z,c,chir)
    for eps in (1,-1):
        d = scale(add(i,scale(chir,eps)),Q(1,2))
        test_dirac(d,i,z,c,chir)
        for m in (Q(0),Q(1,7),Q(-1,3)):
            assert pf(mul(c,add(d,scale(add(i,scale(d,-1)),m))))==-m
    for d in range(1,5):
        assert pf(kron(c,ident(d)))==(-1)**d
        for p in permutations(range(d)):
            for signs in product((-1,1),repeat=d):
                g = [[x*signs[k] for x in ident(d)[p[k]]] for k in range(d)]
                assert det(g)**4==1
                assert mul(g,tr(g))==ident(d)
    for n in (4,6,8):
        f = [[((i+1)**(j+1)+j)%13-6 for j in range(n)] for i in range(4)]
        for rank in (0,n-2,n):
            m = [[(j-i)**3+(j-i)**7 if max(i,j)<rank else 0 for j in range(n)] for i in range(n)]
            assert exterior(m,f)==coefficients(m,f)
        assert exterior(scale(ident(n),0),ident(n))=={(1<<n)-1:(-1)**(n//2)}


def test_dirac(d,i,z,c,chir):
    p = add(i,scale(d,-1))
    s = mul(chir,p)
    m = mul(c,d)
    assert tr(m)==scale(m,-1)
    assert add(mul(d,chir),mul(chir,d))==scale(mul(d,chir,d),2)
    gen = block(s,chir,mul(chir,d),z)
    joint = block(m,z,z,scale(c,-1))
    assert add(mul(tr(gen),joint),mul(joint,gen))==scale(joint,0)
    for mass in (0,Q(1,7),1,3):
        mm = mul(c,add(d,scale(p,mass)))
        assert add(mul(tr(s),mm),mul(mm,s))==scale(mul(c,p,chir,p),2*mass)
    src = [row+row for row in i]
    coeff = exterior(joint,src)
    nu = sum(s[k][k] for k in range(4))
    assert coeff and all((w&3).bit_count()-(w>>2).bit_count()==nu for w in coeff)


def nonsplit():
    # Pin(2) with section j, j^2=-1. Angles are in turns.
    def mulg(x,y):
        a,f = x
        b,g = y
        return ((a+(-1)**f*b+Q(f*g,2))%1,(f+g)%2)
    def inv(x):
        a,f = x
        return ((-(-1)**f*(a+Q(f,2)))%1,f)
    units = [(Q(i,6),f) for i in range(6) for f in range(2)]
    for x,y,z in product(units,repeat=3):
        assert mulg(mulg(x,y),z)==mulg(x,mulg(y,z))
    for f in (0,1):
        for x in units:
            assert mulg(x,inv(x))==(0,0)
            if x[1]==1:
                assert mulg(x,x)==(Q(1,2),0)
            assert mulg(mulg((0,f),(x[0],0)),inv((0,f)))==(((-1)**f*x[0])%1,0)
    for links in product(units,repeat=4):
        if sum(v[1] for v in links)%2:
            continue
        u,omega,angle,sign=(0,0),(0,0),0,1
        for k,(a,f) in enumerate(links):
            v,rep = (a,f),(0,f)
            if k>=2:
                v,rep=inv(v),inv(rep)
                a=-(-1)**f*a
            u,omega = mulg(u,v),mulg(omega,rep)
            angle += sign*a
            sign *= (-1)**f
        assert u==((angle+omega[0])%1,0)


if __name__=='__main__':
    legendre()
    spin_and_grassmann()
    nonsplit()
    print('hop ranges 6147 -> 265; orientation, saturation, axial and nonsplit laws passed')
