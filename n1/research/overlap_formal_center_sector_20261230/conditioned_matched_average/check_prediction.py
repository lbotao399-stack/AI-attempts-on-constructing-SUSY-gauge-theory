"""Exact finite disintegration checks on unequal, correlated laws."""
from fractions import Fraction as Q
from itertools import combinations, product

counts = dict(estimates=0, negative=0, zero=0, clipped=0, exchanges=0,
              rounded=0, cells=0, tiny=0, impossible=0)


def law(m, seed):
    states = {}
    for z, bits in product(range(4), product((0,1), repeat=m)):
        i = sum(bit * (j+2) for j,bit in enumerate(bits))
        # Opposing modes, zero strings, exterior information and a hard weight.
        mode = (i == (0 if seed%2 else m*(m+3)//2))
        factor = (i+seed*3+z*7+bits[-1]*seed*z) % 6
        weight = (1+320*mode) * factor
        if (i+seed)%5==0 or (z==3 and i!=m*(m+3)//2 and seed%2==0):
            weight = 0
        if weight:
            # Four equal-width derivative intervals of the same clipped trace.
            heights = [(z*seed+(j+2)*i+j*j+bits[j%m]) % 5 for j in range(7)]
            score = tuple(sum(k>=a for k in heights) for a in range(1,5))
            states[z,bits] = (weight, score)
    total = sum(w for w,f in states.values())
    return {x:(Q(w,total),f) for x,(w,f) in states.items()}


def avg(rows):
    return tuple(sum(w*f[i] for w,f in rows) for i in range(4))


def mul(a,f):
    return tuple(a*x for x in f)


def sub(f,g):
    return tuple(x-y for x,y in zip(f,g))


def norm(f):
    return Q(sum(map(abs,f)),4)


def moment(f):
    return (sum(f),sum(f)**2,sum(i*a for i,a in enumerate(f)),f[2])


def rounding(p):
    hi = Q(1,16)
    lo = 0
    while hi<p:
        lo,hi = hi,hi*2
    r = {lo:(hi-p)/(hi-lo),hi:(p-lo)/(hi-lo)}
    assert sum(r.values()) == 1 and sum(a*b for a,b in r.items())==p
    return r

def posterior(A, h, cut):
    lam = sum(w for w,f in A.values())
    A = {x:(w/lam,f) for x,(w,f) in A.items()}
    mu = avg(list(A.values()))
    D = {x:sub(f,mu) for x,(w,f) in A.items()}
    R = max(map(norm,D.values()))
    def read(p):
        return (sum(w*p[x] for x,(w,f) in A.items()),
                avg([(w*p[x],D[x]) for x,(w,f) in A.items()]))
    d,n = read(h)
    for p in cut:
        t,v = read(p)
        if t<=0:
            counts['negative' if t<0 else 'zero'] += 1
            u = (0,)*4
        elif norm(v)>R*t:
            counts['clipped'] += 1
            u = mul(R/norm(v),v)
        else:
            u = mul(1/t,v)
        left = norm(sub(n,mul(d,u)))
        right = 2*(norm(sub(n,v))+R*abs(t-d))
        assert left <= right <= 4*R*sum(w*abs(h[x]-p[x]) for x,(w,f) in A.items())
        counts['estimates'] += 1
    for limit in [Q(1,2),Q(3),Q(100)]:
        lhs,rhs = [],[]
        for (x,(w,f)),(y,(v,g)) in product(A.items(),repeat=2):
            a = sub(f,g)
            if norm(a)>limit:
                a = mul(limit/norm(a),a)
            lhs.append((2*w*v*h[x],a))
            rhs.append((w*v*(h[x]-h[y]),a))
        assert avg(lhs)==avg(rhs)
        counts['exchanges']+=1

    cells = {}
    code,ordinary = {},{}
    for x,(w,f) in A.items():
        p = h[x]
        levels = rounding(p)
        cells.setdefault(min(levels),[]).append((w,p,f))
        for c,b in levels.items():
            size = c*b/p if p else 0
            assert p*size == c*b
            code.setdefault(c,[]).append((w*p*size,moment(f)))
            ordinary.setdefault(c,[]).append((w*b,moment(f)))
    for c in code:
        assert avg(code[c]) == mul(c,avg(ordinary[c]))
        counts['rounded']+=1
    for c,rows in cells.items():
        mass=sum(w*p for w,p,f in rows)
        if not mass:
            counts['impossible']+=1
        elif c==0:
            assert mass<=Q(1,16)
            counts['tiny']+=1
        else:
            den=sum(w for w,p,f in rows)
            u=avg([(w/den,f) for w,p,f in rows])
            v=avg([(w*p/mass,f) for w,p,f in rows])
            assert all(Q(1,2)<=p*den/mass<=2 for w,p,f in rows)
            assert norm(sub(u,v))<=max(norm(sub(f,u)) for w,p,f in rows)
            counts['cells']+=1


def compare(m,seed):
    X = law(m,seed)
    Y = law(m,seed+1)
    # Each realized prefix has its own law. All prefix and suffix lengths.
    for a in range(m):
        l=m-a
        for pre in product((0,1),repeat=a):
            b={}
            for (z,bits),(v,g) in Y.items():
                if bits[:a]==pre:
                    b[bits[a:]]=b.get(bits[a:],0)+v
            if not b:
                continue
            den=sum(b.values())
            h={x:b.get(x,0)*2**l/den for x in product((0,1),repeat=l)}
            cut=[{} for k in range(l+1)]
            for x in h:
                term=Q(0)
                for k,r in enumerate(cut):
                    for I in combinations(range(l),k):
                        term+=sum(w*(-1)**sum(x[i]!=y[i] for i in I)
                                  for y,w in b.items())/den
                    r[x]=term
                assert cut[0][x]==1 and cut[-1][x]==h[x]
            for z in range(4):
                A={bits[a:]:r for (i,bits),r in X.items() if i==z and bits[:a]==pre}
                if A:
                    posterior(A,h,cut)


if __name__=='__main__':
    for m in [2,3,4,5]:
        for seed in range(1,5):
            compare(m,seed)
    print(counts)
    assert min(counts.values())>0
    # An antisymmetric function using the unseen partner defeats (S4).
    wrong=sum(int(x==y)-int(u==y) for x,u,y in product((0,1),repeat=3) if x==y)
    assert Q(wrong,4)==Q(1,2)
