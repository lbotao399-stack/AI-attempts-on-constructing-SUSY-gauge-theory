"""Independent exact checks for the positive nodes and the occupied-word formula."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod
from collections import Counter


counts = Counter()


def check(key, lhs, rhs):
    if lhs != rhs:
        raise AssertionError((key, lhs, rhs))
    counts[key] += 1


def subsets(values, degree=None):
    values = tuple(values)
    for n in range(len(values) + 1) if degree is None else (degree,):
        yield from combinations(values, n)


def sign(order):
    return (-1) ** sum(i > j for n, i in enumerate(order) for j in order[n+1:])


def pf(matrix):
    if not matrix:
        return Q(1)
    if len(matrix) % 2:
        return Q(0)
    return sum((-1)**(j+1)*val*pf(tuple(
        row[1:j] + row[j+1:] for k, row in enumerate(matrix[1:], 1) if k != j))
        for j, val in enumerate(matrix[0]) if j and val)


def det(matrix):
    if not matrix:
        return Q(1)
    return sum((-1)**i * x * det(tuple(row[:i]+row[i+1:] for row in matrix[1:]))
               for i, x in enumerate(matrix[0]) if x)


def test_block():
    import sympy as sp
    z, t = sp.symbols("z t")
    c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    J = sp.Matrix([[0, 1], [-1, 0]])
    D = sp.kronecker_product(sp.Matrix([[c*c, s*c], [-s*c, c*c]]), sp.eye(2))
    C = sp.diag(-J, J)
    Dz = z*sp.eye(4)+(1-z)*D
    p = c*c+z*z*s*s
    M = sp.kronecker_product(sp.Matrix([[z*s*s,c*s],[c*s,-z*s*s]]),J)
    for value in Dz.T*Dz-p*sp.eye(4):
        check('circle', sp.cancel(value), 0)
    for value in Dz*((1-z)*M*C+p*sp.eye(4))-p*sp.eye(4):
        check('positive inverse', sp.cancel(value), 0)
    def rows(A):
        return tuple(tuple(row) for row in A.tolist())
    check('orientation', sp.cancel(pf(rows(C*Dz))/pf(rows(C))-p), 0)
    check('top', sp.cancel(pf(rows(M))+p*s*s), 0)
    for sigma in (-1, 1):
        for d in (0, 1):
            val = z+(1-z)*d
            check('isolated', sp.cancel((val**-1-1)*val/(1-z)), 1-d)
            check('isolated', pf(rows(-sigma*J*val))/pf(rows(-sigma*J)), val)


class Model:
    """Real spin-paired rows. Spectral heights need not be simple."""

    def __init__(self, mixed, zero, matching):
        self.mixed = tuple(mixed)
        self.zero = tuple(zero)
        self.matching = tuple(matching)
        self.chi = (1,-1)*len(self.mixed)+self.zero+self.matching
        self.lines = tuple(range(len(self.chi)))
        self.indices = tuple(range(2*len(self.lines)))
        self.height = tuple(c for c, s in self.mixed for _ in range(4))
        self.height += (0,)*(2*len(zero))+(1,)*(2*len(matching))
        self.heights = tuple(sorted(set(self.height)))
        self.eye = tuple(tuple(int(i == j) for j in self.indices) for i in self.indices)
        self.terms = {(): Q(1)}
        # Independent massless occupied ket from the mixed two-slot and top entries.
        for b,(c,s) in enumerate(self.mixed):
            n = 4*b
            self.extend({(): c*c, (n,n+3): c*s, (n+1,n+2): -c*s,
                         tuple(range(n,n+4)): -s*s})
        for i,sigma in enumerate(zero, 2*len(mixed)):
            self.extend({(2*i,2*i+1): Q(sigma)})
        self.monomials = {n: tuple((k,v) for k,v in self.terms.items() if len(k)==n)
                          for n in {len(k) for k in self.terms}}
        # Keep only one model in the evaluation caches.
        self.evaluate = cache(self._evaluate)
        self.node = cache(self._node)

    def extend(self, block):
        self.terms = {k+j:v*w for k,v in self.terms.items() for j,w in block.items()}

    def paired(self, lines):
        return tuple(self.eye[j] for i in lines for j in (2*i,2*i+1))

    def _evaluate(self, rows):
        if not rows:
            return self.terms.get((), Q(0))
        if len(rows) > len(self.indices) or len(set(rows)) != len(rows):
            return Q(0)
        simple = []
        for row in rows:
            occupied = tuple(i for i,x in enumerate(row) if x)
            if not occupied:
                return Q(0)
            if len(occupied) != 1:
                break
            simple.append(occupied[0])
        else:
            if len(set(simple)) != len(simple):
                return Q(0)
            return prod(row[j] for row,j in zip(rows,simple))*sign(simple)*self.terms.get(
                tuple(sorted(simple)), Q(0))
        return sum(v*det(tuple(tuple(row[j] for j in idx) for row in rows))
                   for idx,v in self.monomials.get(len(rows), ()))

    def _node(self, z):
        # All massive contractions, formed before applying the projected rows.
        S = [[Q(0)]*len(self.indices) for i in self.indices]
        def put(i,j,x):
            S[i][j], S[j][i] = x, -x
        vacuum = Q(1)
        for b,(c,s) in enumerate(self.mixed):
            d = c*c+z*z*s*s
            vacuum *= d
            n = 4*b
            put(n,n+1,z*s*s/d)
            put(n+2,n+3,-z*s*s/d)
            put(n,n+3,c*s/d)
            put(n+1,n+2,-c*s/d)
        for i,sigma in enumerate(self.zero, 2*len(self.mixed)):
            vacuum *= z
            put(2*i,2*i+1,sigma/z)
        return vacuum,S

    def massive(self, z, rows):
        vacuum,S = self.node(z)
        sr = tuple(tuple((j,x) for j,x in enumerate(r) if x) for r in rows)
        return vacuum * pf(tuple(tuple(sum(x*S[i][j]*y for i,x in f for j,y in g)
                                       for g in sr) for f in sr))

    def insertion(self, rows):
        available = (len(self.indices)-len(rows))//2
        return tuple(sum(prod(self.chi[e] for e in A)*self.evaluate(self.paired(A)+rows)
                         for A in subsets(self.lines,k))
                     for k in range(available+1))

    def row(self, sigma, seed, spin):
        return tuple((1+(2*j+seed) % 5)*(-1)**(j*seed)
                     if self.chi[j]==sigma and spin==i else 0
                     for j in self.lines for i in (0,1))

    def project(self, row, c):
        return tuple(x if h==c else 0 for x,h in zip(row,self.height))


def chebyshev():
    # T_h at the transformed evaluation point by the polynomial recurrence.
    for h in range(1, 97):
        b = Q(h+2,h)
        x = Q((h+1)**2+1,(h+1)**2-1)
        u,v = Q(1), x
        for j in range(h):
            u,v = v,2*x*v-u
        check('Chebyshev evaluation',u,(b**h+b**-h)/2)
        check('Chebyshev bound', u < 4, True)
    yield (Q(1),Q(-1))
    yield (Q(1),Q(0),Q(-1))
    yield (Q(1),Q(1,2),Q(-1,2),Q(-1))


def rules():
    for x in chebyshev():
        h = len(x)-1
        r = Q(1,5)
        zs = tuple(r/4*((1+t)+(1-t)/(h+1)**2) for t in x)
        w = tuple(prod(t/(t-z) for t in zs if t!=z) for z in zs)
        for k in range(0,16):
            coeff = sum(a*z**k for z,a in zip(zs,w))
            if k <= h:
                check('exact moments', coeff, int(k==0))
            else:
                check('tail moments', abs(coeff) <= 4*r**k/2**(h+1), True)
        b = Q(h+2,h)
        check('absolute weights', sum(map(abs,w)), (b**h+b**-h)/2)
        yield h,r,zs,w


def test_words(model, rule):
    h,r,zs,w = rule
    masks = model.heights
    observed = model.row(1, 4, 0), model.row(-1, 3, 1)
    failures = 0
    for extra in ((),(observed[0],),observed,observed+(
            model.row(1,1,1),model.row(-1,5,0))):
        for k in (0,1,2,3,4,6):
            if (k+len(extra))%2 or k+len(extra)>len(model.indices):
                continue
            raw = tuple(model.row((-1)**(i//2),i+1,i%2) for i in range(k))
            if k==2:
                raw = observed
            choices = tuple(tuple(model.project(row,c) for c in masks
                                  if any(model.project(row,c))) for row in raw)
            tuples = list(product(*choices))
            if not tuples:
                continue
            if len(tuples)>75:
                # A known subset for the atomic test. No additivity test on a subset.
                sample = tuples[::len(tuples)//64+1]
            else:
                sample = tuples
            vals = Q(0)
            lhs = Q(0)
            rhs = Q(0)
            for rr in sample:
                rows = tuple(rr)+extra
                coeff = model.insertion(rows)
                truth = model.evaluate(rows)
                check('constant coefficient',coeff[0],truth)
                vals += truth
                interp = Q(0)
                for z,a in zip(zs,w):
                    direct = model.massive(z,rows)
                    check('positive reconstruction', direct,
                          sum(c*z**j for j,c in enumerate(coeff)))
                    interp += a*direct
                lhs += abs(truth-interp)
                rhs += sum(abs(c)*r**j for j,c in enumerate(coeff))
                if truth != interp:
                    failures += 1
                if len(coeff)<=h+1:
                    check('polynomial exactness',interp,truth)
            if len(sample)==len(tuples):
                check('mask additivity',vals,model.evaluate(raw+extra))
            check('absolute interpolation error',lhs<=4*rhs/2**(h+1),True)
    return failures


def test_convolution(model):
    # Non-coordinate retained pair from each chirality and every sublist thereof.
    output = tuple(model.row(sigma, 3, j) for sigma in (1,-1) for j in (0,1))
    def tail(pairset):
        return tuple(output[2*i+j] for i in pairset for j in (0,1))
    @cache
    def positive(A):
        if len(A)!=len(set(A)):
            return Q(0)
        result = Q(0)
        for D in subsets((0,1)):
            val = prod(model.chi[i] for i in A)*(-1)**int(1 in D)*model.evaluate(
                model.paired(A)+tail(D))
            check('complete-pair positivity', val>=0, True)
            result += val
        return result
    @cache
    def H(A,j):
        return factorial(j)*sum(positive(tuple(sorted(A+E))) for E in subsets(
            tuple(e for e in model.lines if e not in A),j))
    @cache
    def square(A,m):
        left = Q(0)
        # Every ordered distinct coordinate tuple, up to the m! order multiplicity.
        allowed = tuple(i for i in model.indices if (i//2) not in A)
        for cols in subsets(allowed,m):
            prefix = model.paired(A)+tuple(model.eye[c] for c in cols)
            for out in subsets(output):
                val = model.evaluate(prefix+out)
                left += val*val
        return left*factorial(m)
    rho = Q(2,9)
    R = rho/2
    sets = tuple(subsets(model.lines))
    price = sum(rho**len(A)*positive(A) for A in sets)
    for m in range(7):
        for A in sets:
            right = sum(comb(m,j)*H(A,j)*H(A,m-j) for j in range(m+1))
            check('doubled full output',square(A,m),right)
        moment = sum(R**len(A)*H(A,m) for A in sets)
        check('ordered set count',moment,
              factorial(m)*sum(comb(len(A),m)*R**(len(A)-m)*positive(A)
                                for A in sets if len(A)>=m))
        check('common radius', moment*(rho-R)**m <= factorial(m)*price,True)


if __name__=='__main__':
    test_block()
    choices = list(rules())
    total_failures = 0
    g = Q(3,5),Q(4,5)
    p = Q(5,13),Q(12,13)
    for mix,zero,unit in [((g,p),(),()), ((g,g),(),()),
                          ((g,),(1,-1),()), ((g,),(1,1),(-1,-1)),
                          ((p,),(-1,-1),(1,1)), ((),(1,1,-1,-1),())]:
        M = Model(mix,zero,unit)
        for rule in choices:
            total_failures += test_words(M,rule)
        if len(M.lines)<=4:
            test_convolution(M)
        M.evaluate.cache_clear()
    check('nonzero errors tested',total_failures>0,True)
    print(dict(sorted(counts.items())))
    print(f'{total_failures} nonzero truncation errors; {sum(counts.values())} checks passed')
