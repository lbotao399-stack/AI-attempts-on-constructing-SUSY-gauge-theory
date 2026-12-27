"""Independent finite checks. Run with Python 3.10 or later and assertions enabled.

Divided Taylor coefficients in the (F,H,E) color basis of sl2.
On weight-zero monomials we quotient by the two raising maps from
the preceding weights. Over C this is naturally the singlet space.
A modular rank is used only as a lower bound on an integer matrix.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
from fractions import Fraction as Q

P = 65537
assert all(P % i for i in range(2, isqrt(P)+1))


def add(v, i, a):
    t = v.get(i, 0) + a
    if t:
        v[i] = t
    else:
        v.pop(i, None)


class Echelon:
    def __init__(self):
        self.rows = {}

    def reduce(self, x):
        x = {i: a % P for i, a in x.items() if a % P}
        rest = {}
        while x:
            i = max(x)
            t = x.pop(i)
            if i not in self.rows:
                rest[i] = t
                continue
            for j, a in self.rows[i].items():
                y = (x.get(j, 0) - t*a) % P
                if y:
                    x[j] = y
                else:
                    x.pop(j, None)
        return rest

    def insert(self, col):
        x = self.reduce(col)
        if x:
            i = max(x)
            inv = pow(x.pop(i), -1, P)
            self.rows[i] = {j: v*inv % P for j, v in x.items()}

    def __len__(self):
        return len(self.rows)


# (odd, degree in the two variables, degree in variable 1, color weight)
# Color bracket, with [H,E]=2E, [E,F]=H, [H,F]=-2F.
def bracket(u, v):
    if u == v:
        return 0
    if u < v:
        return -bracket(v, u)
    return 1 if (u,v) == (1,-1) else -2


@lru_cache(None)
def on_letter(a, op):
    e, d, i, t = a
    if op == 'C':
        return [(((e,d,i,t+1),), bracket(-1,t+1))] if t < 1 else []
    if op == 'J':
        return [(((e,d,i+1,t),), i+1)] if i < d else []
    if op == 'p':
        return [(((e,d+1,i+1,t),), i+1)]
    if op == 's':
        return [(((e,d+1,i,t),), d-i+1)]
    assert op == 'D'
    ans = []
    for u in (-1,0,1):
        v = t-u
        if abs(v)>1 or u==v or (e and u<v):
            continue
        for j,h in product(range(i+1), range(d-i+1)):
            if j+h == 0 or (e and j+h==d):
                continue
            ans.append((((1,j+h,j,u),(e,d-j-h,i-j,v)),bracket(u,v)))
    return ans


def sort_word(w):
    odd = [a for a in w if a[0]]
    if len(set(odd)) < len(odd):
        return (), 0
    return tuple(sorted(w)), (-1)**sum(a>b for a,b in combinations(odd,2))


def apply(x, op):
    out = {}
    for w, t in x.items():
        for k,a in enumerate(w):
            for b, c in on_letter(a,op):
                v, sign = sort_word(w[:k]+b+w[k+1:])
                if sign:
                    add(out,v,sign*c*t)
            if op == 'D' and a[0]:
                t = -t
    return out


def multiply(x,y):
    out = {}
    for a,t in x.items():
        for b,u in y.items():
            v,s = sort_word(a+b)
            if s:
                add(out,v,s*t*u)
    return out


@lru_cache(None)
def pieces(e,d,m):
    letters = [(e,d,i,t) for i in range(d+1) for t in (-1,0,1)]
    it = combinations if e else combinations_with_replacement
    blocks = defaultdict(list)
    for w in it(letters,m):
        blocks[sum(a[3] for a in w),sum(2*a[2]-d for a in w)].append(w)
    return blocks


def parts(n,m,lo):
    if not m:
        if not n:
            yield ()
        return
    for a in range(lo,n//m+1):
        for rest in parts(n-a,m-1,a):
            yield (a,)+rest


@lru_cache(None)
def patterns(n,r,k):
    ans = []
    for u in range(r,n-2*k+1):
        for c in parts(u,r,1):
            if any(m>3*(d+1) for d,m in Counter(c).items()):
                continue
            for b in parts(n-2*k-u,k,0):
                ans.append(tuple(sorted([(1,d) for d in c]+[(0,d) for d in b])))
    return ans


@lru_cache(None)
def factors(pat):
    return tuple(pieces(e,d,m) for (e,d),m in Counter(pat).items())


def words(pat,a=0,b=0):
    fs = factors(pat)
    def walk(j,u,v):
        if j==len(fs)-1:
            yield from fs[j].get((u,v),())
        else:
            for (h,i),lst in fs[j].items():
                for tail in walk(j+1,u-h,v-i):
                    for head in lst:
                        yield head+tail
    yield from walk(0,a,b)


@lru_cache(None)
def multiplicity(pat):
    c = {(0,0):1}
    for f in factors(pat):
        acc = Counter()
        for (a,b),m in c.items():
            for (x,y),lst in f.items():
                acc[a+x,b+y] += m*len(lst)
        c = acc
    z = c[0,0]-c[-1,0]-c[0,-2]+c[-1,-2]
    assert z>=0
    return z


def dim(n,r,k):
    return sum(multiplicity(p) for p in patterns(n,r,k))


@lru_cache(None)
def quotient(pat):
    e = Echelon()
    for op, i, j in [('C',-1,0),('J',0,-2)]:
        for w in words(pat,i,j):
            e.insert(apply({w:1},op))
    assert sum(1 for _ in words(pat))-len(e)==multiplicity(pat)
    return e


@lru_cache(None)
def project(w):
    pat = tuple(a[:2] for a in w)
    if not multiplicity(pat):
        return {}
    return quotient(pat).reduce({w:1})


def vector(x):
    z = {}
    for w,t in x.items():
        for a,v in project(w).items():
            add(z,a,t*v)
    return z


@lru_cache(None)
def image(n,r,k):
    space = Echelon()
    if r<0 or not dim(n,r+1,k):
        return space
    for p in patterns(n,r,k):
        if not multiplicity(p):
            continue
        # D descends to coinvariants. Taking only nonpivots is enough.
        rel = quotient(p)
        for w in words(p):
            if w not in rel.rows:
                d = apply({w:1},'D')
                assert not apply(d,'D')
                space.insert(vector(d))
    return space


def finite():
    # Each tuple records dimensions and LOWER bounds for the two adjacent ranks.
    jobs = {
        (6,1): [(0,0,0),(1,0,1),(1,0,1)],
        (6,2): [(1,0,1),(3,1,2),(2,1,0)],
        (6,3): [(1,1,0),(2,2,0)],
        (8,4): [(8,3,4),(9,7,2),(2,2,0)],
        (10,4): [(10,1,9),(36,20,16),(9,7,2),(0,0,0)],
        (10,5): [(22,9,13),(22,16,5),(3,2,1)],
        (10,6): [(15,13,2),(5,5,0),(1,1,0)],
        (14,10): [(1,1,0),(0,0,0),(0,0,0)],
        (14,9): [(11,10,1),(1,1,0),(0,0,0)],
        (14,8): [(46,36,10),(15,14,1),(0,0,0),(0,0,0)],
    }
    for (n,r), target in jobs.items():
        got = [(dim(n,r,k),len(image(n,r-1,k)),len(image(n,r,k)))
               for k in range((n-r)//2+1)]
        print('N r',n,r,got,'H bound',sum(m-a-b for m,a,b in got))
        assert got==target
    assert dim(6,1,2)==1 and dim(6,3,2)==0
    assert dim(10,4,1)-len(image(10,3,1))==16 and dim(10,6,1)==5
    assert [dim(18,12,k) for k in range(4)]==[0]*4
    print('N=18 r=12 all singlet counts zero')


def determinant():
    # Dual Killing form h^2+ef, polarized. S uses twice that form.
    S = {}
    for t in (-1,0,1):
        w,s = sort_word(((1,1,1,t),(1,1,0,-t)))
        S[w] = s*(2 if t==0 else 1)
    for op in 'CJD':
        assert not apply(S,op)
    pp = apply(apply(S,'p'),'p')
    ss = apply(apply(S,'s'),'s')
    ps = apply(apply(S,'p'),'s')
    f = multiply(pp,ss)
    for a,t in multiply(ps,ps).items():
        add(f,a,-t)
    for op in 'CJD':
        assert not apply(f,op)
    cartan = {w:t for w,t in f.items() if all(a[3]==0 for a in w)}
    assert cartan
    assert image(8,3,0).reduce(vector(f))
    print('N=8 determinant is closed, Cartan terms',len(cartan),'outside D image mod',P)


def signs():
    for e in (0,1):
        for d in range(e,15-2*(1-e)):
            for i,t in product(range(d+1),(-1,0,1)):
                a = {((e,d,i,t),):1}
                da = apply(a,'D')
                assert not apply(da,'D')
                for op in 'CJ':
                    assert apply(da,op)==apply(apply(a,op),'D')
    print('D squared and the two raising commutators vanish on all letters through 14')


def span_check():
    # Jets sorted with odd first, in divided Taylor coordinates as above.
    # Test that no nonzero linear functional annihilates all higher columns.
    # A label is (minus parity, total Taylor order, order in variable 1).
    import math
    def canon(word):
        sign = 1
        for a,b in combinations(word,2):
            asym = bool(a[0]*b[0]) != (len(word)==3)
            if a==b and asym:
                return (),0
            if a>b and asym:
                sign = -sign
        return tuple(sorted(word)),sign

    def modes(a):
        e,d,i = a
        yield 'p', (e,d+1,i+1), i+1
        yield 's', (e,d+1,i), d+1-i
        if e:
            yield 'B', (0,d,i), 1
            if i:
                yield 'Bx', (0,d-1,i-1), 1
            if i<d:
                yield 'By', (0,d-1,i), 1
        else:
            for u in range(4):
                v = math.prod(range(i+1,i+u+1))*math.prod(range(d-i+1,d-i+4-u))
                yield 'Z'+str(u), (-1,d+3,i+u), v

    def labels(n):
        for e in (-1,0):
            d = n-2*(1+e)
            for i in range(d+1):
                yield e,d,i

    def basis(n,k):
        for h in parts(n,k,1):
            for w in product(*(labels(i) for i in h)):
                x,s = canon(w)
                if s:
                    yield x

    for k,start in [(2,4),(3,5)]:
        blocks = {}
        for n in range(start-2,15):
            blocks[n] = sorted(set(basis(n,k)))
            if n<start:
                continue
            ids = {x:i for i,x in enumerate(blocks[n])}
            pivots = {}
            for step in [2,1]:
                for w in blocks[n-step]:
                    rows = defaultdict(dict)
                    odd_sign = 1
                    for j,a in enumerate(w):
                        for mode,b,c in modes(a):
                            if (mode=='B') != (step==2):
                                continue
                            t,s = canon(w[:j]+(b,)+w[j+1:])
                            if s:
                                add(rows[mode],ids[t],s*c*(1 if mode in ('p','s') else odd_sign))
                        if a[0]:
                            odd_sign *= -1
                    for eq in rows.values():
                        while eq:
                            i = min(eq)
                            t = eq.pop(i)%P
                            if not t:
                                continue
                            if i not in pivots:
                                inv = pow(t,-1,P)
                                pivots[i] = {j:(v*inv)%P for j,v in eq.items() if v%P}
                                break
                            for j,v in pivots[i].items():
                                b = (eq.get(j,0)-t*v)%P
                                if b:
                                    eq[j] = b
                                else:
                                    eq.pop(j,None)
            print('span',k,n,len(pivots),len(ids))
            assert len(pivots)==len(ids)


def shell_signs():
    """Test the post-contraction sign identities, not a continuum shell integral."""
    from math import prod
    def rise(i,n):
        return prod(range(i+1,i+n+1))

    def zz(a,g):
        # -2g p^3 c - 3(pg) p^2 c - (p^2g)pc on b, p along direction 1.
        e,d,i,t = a
        if e:
            return {}
        j = d-i
        x,y = g
        out = {}
        for m,c in enumerate((-2,-3,-1)):
            if m>x or i<x-m or j<y:
                continue
            r = i-x+m
            z = (1,r+3-m+j-y,r+3-m,t)
            add(out,(z,),c*rise(x-m,m)*rise(r,3-m))
        return out

    def xx(a,g):
        # Independent -3p(g[pc,pc]) on b, including both bracket orders.
        e,d,i,t = a
        x,y = g
        u,v = i+1-x,d-i-y
        out = {}
        if e or min(u,v)<0:
            return out
        for j,h,p in product(range(u+1),range(v+1),(-1,0,1)):
            q = t-p
            if abs(q)>1 or q==p:
                continue
            w,s = sort_word(((1,j+1+h,j+1,p),(1,u-j+1+v-h,u-j+1,q)))
            add(out,w,-3*(i+1)*bracket(p,q)*s*(j+1)*(u-j+1))
        return out

    def bb(a,g):
        e,d,i,t = a
        x,y = g
        if not e or i<x or d-i<y:
            return {}
        return {((0,d-x-y,i-x,t),):1}

    def odd_action(f,x,g):
        out = {}
        for w,t in x.items():
            for j,a in enumerate(w):
                for z,u in f(a,g).items():
                    r,s = sort_word(w[:j]+z+w[j+1:])
                    if s:
                        add(out,r,s*u*t)
                if a[0]:
                    t = -t
        return out

    def anti(f,x,g):
        out = apply(odd_action(f,x,g),'D')
        for w,t in odd_action(f,apply(x,'D'),g).items():
            add(out,w,t)
        return out

    count = wrong = 0
    for d in range(10):
        for i,t,g in product(range(d+1),(-1,0,1),((0,0),(1,0),(0,1),(2,0))):
            a = (0,d,i,t)
            lhs = anti(zz,{(a,):1},g)
            rhs = xx(a,g)
            assert lhs==rhs
            count += 1
            wrong += int(lhs!={w:-c for w,c in rhs.items()})
    assert wrong>0
    print('Z-X shell sign cases',count,'opposite sign rejected',wrong)

    for i,j in product(range(1,5),range(1,5)):
        for e in (0,1):
            v = {}
            for t in (-1,0,1):
                w,s = sort_word(((1,i,i,t),(e,j,0,-t)))
                add(v,w,s*(2 if t==0 else 1))
            assert not apply(v,'C')
            for g in ((0,0),(1,0),(0,1)):
                assert not anti(bb,v,g)
    print('B shell anticommutator on invariant dots OK')


def profile_signs():
    # Exact tests on a compact polynomial density (1-u^2)^8 on [-1,1].
    # Tensor factors in the other coordinates carry integral one.
    from math import comb
    def moment(m):
        return Q(2,m+1) if m%2==0 else Q(0)
    def poly(u,m,n):
        return sum(comb(n,i)*u**(n-i)*Q(3,5)**i*moment(i+m)
                   for i in range(n+1))
    for k in range(1,15):
        c = Q(-2,7)
        t = Q(3,5)
        # Differentiate the normalized translated profile and integrate a monomial.
        for direction in ('center','width'):
            lhs = rhs = Q(0)
            p = int(direction=='width')
            for j in range(9):
                r = (-1)**j*comb(8,j)
                rhs += k*r*poly(c,2*j+p,k-1)
                # -f'(u) and -[f(u)+uf'(u)] in normalized u coordinates.
                if 2*j+p:
                    lhs -= r*(2*j+p)*poly(c,2*j+p-1,k)/t
            assert lhs==rhs
            assert (lhs==0)==(direction=="width" and k==1)
    print('center and width derivative signs: 28 exact moments, 27 wrong signs rejected and 1 vanishing width moment')


def scales():
    # Pairing with width t=R^64 and loss 1/4. Singleton side costs R^-9.
    for u in (6,10):
        inner = 64*Q(3,4)-(u+1)-9
        correction = 64*Q(3,4)-u-Q(1,4)-9
        outer = Q(1501,2)+1-Q(33,2)-Q(1,4)-64*11
        assert min(inner,correction,outer)>0
        print('u',u,'endpoint powers',inner,correction,outer)
    # Stress the quantifier rule without giving an empirical bound on B.
    for B in [1,1000,10**9]:
        ell = 3*63*B+Q(41,2)
        assert ell+1-Q(27,2)-Q(1,4)-3*63*B == Q(31,4)
    print('rescaled cluster exponents OK')


if __name__=='__main__':
    print('deterministic coinvariant calculation over',P)
    signs()
    shell_signs()
    profile_signs()
    scales()
    finite()
    determinant()
    span_check()
    print('PASS')
