"""Exact independent exterior-polynomial check on one 12-component site.

These are finite algebra/sign mutations, not tests of actual lattice overlap,
gauge integration, physical convergence, or any quantitative estimate.
"""
from itertools import product
from collections import defaultdict
import sympy as s

I = s.I
DIM = 12
FULL = (1 << DIM) - 1
C_t = s.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0],
                [0, 0, 0, -1], [0, 0, 1, 0]])
C_o = -C_t
gamma5 = s.diag(1,1,-1,-1)
spincolor = lambda M: s.kronecker_product(M, s.eye(3))

def tidy(p):
    return {k:s.expand(v) for k,v in p.items() if s.expand(v) != 0}

def add(p,q):
    r = defaultdict(lambda: s.Integer(0), p)
    for k,v in q.items(): r[k] += v
    return tidy(r)

def smul(c,p): return tidy({k:c*v for k,v in p.items()})

def mul(p,q):
    r = defaultdict(lambda: s.Integer(0))
    for a,x in p.items():
        for b,y in q.items():
            if a & b: continue
            swaps = sum((b & ((1 << i)-1)).bit_count()
                        for i in range(DIM) if a & (1 << i))
            r[a|b] += (-1)**swaps*x*y
    return tidy(r)

ONE = {0:s.Integer(1)}
gen = lambda i: {1<<i:s.Integer(1)}
B = lambda p: p.get(FULL, s.Integer(0))
phase = lambda p: tidy({k:I**k.bit_count()*v for k,v in p.items()})

def quad(M):
    q = {}
    for i,j in product(range(DIM), repeat=2):
        if M[i,j] != 0:
            q = add(q,smul(M[i,j]/2,mul(gen(i),gen(j))))
    return q

def gauss(M):
    q = quad(M)
    cur=ONE
    total=ONE
    for k in range(1,DIM//2+1):
        cur=mul(cur,q)
        total=add(total,smul(1/s.factorial(k),cur))
    return total

def bilinear(C,u):
    P=(s.eye(4)+(1 if u else -1)*gamma5)/2
    return smul(2,quad(spincolor(C*P)))

def centered(C,u,c=6): return add(bilinear(C,u),{0:-s.Integer(c)})

assert C_o == -C_t
assert phase(ONE) == ONE
assert I**DIM == 1
for u in (False,True):
    P=(s.eye(4)+(1 if u else -1)*gamma5)/2
    co = sum((C_o*P)[a,b]*C_o[b,a] for a,b,c in product(range(4),range(4),range(3)))
    wrong_index = sum((C_o*P)[a,b]*C_o[a,b] for a,b,c in product(range(4),range(4),range(3)))
    wrong_charge = sum((C_o*P)[a,b]*C_t[b,a] for a,b,c in product(range(4),range(4),range(3)))
    assert co == -6 and wrong_index == wrong_charge == 6
    assert phase(centered(C_t,u)) == centered(C_o,u)
    assert phase(centered(C_t,u)) != centered(C_o,u,0)
    assert phase(centered(C_t,u)) != centered(C_o,u,12)
    assert phase(centered(C_t,u)) != centered(C_t,u)
    A=gauss(-spincolor(C_o))
    numer=B(mul(A,bilinear(C_o,u)))
    den=B(A)
    assert den != 0 and s.cancel(numer/den)==-6
    for p,q in product(range(DIM),repeat=2):
        assert s.cancel(B(mul(A,mul(gen(p),gen(q))))/den)==spincolor(C_o)[q,p]
    print("both-chiral contact",u,"correct",co,"index/charge mutations",wrong_index,wrong_charge)

# Distinct complex mixing coefficients within the two bilinear rows,
# unchanged across all word lengths. This is not a proof of physical Z itself.
Z=s.Matrix([[1+I, 2],[-3,2-I]])
def mixed(C,u):
    return add(smul(Z[int(u),0],centered(C,False)),
               smul(Z[int(u),1],centered(C,True)))
def word(fields):
    r=ONE
    for p in fields:r=mul(r,p)
    return r
for n in (0,1,2,3):
    for labs in product((False,True),repeat=n):
        assert phase(word([mixed(C_t,u) for u in labs]))==word([mixed(C_o,u) for u in labs])
# Wrong projection of an odd strength term fails at the exterior-polynomial level.
wrong_even_row=add(mixed(C_t,True),gen(0))
assert phase(wrong_even_row) != mixed(C_o,True)

# Arbitrary finite skew matrices with ranks 12, 10, 0; no inverse used.
# First use the physical charge-like block pattern with nonuniform coefficients.
for weights in ([1,2,3,4,5,6],[1,2,3,4,5,0],[0]*6):
    M=s.zeros(DIM)
    for j,w in enumerate(weights):
        M[2*j,2*j+1]=w
        M[2*j+1,2*j]=-w
    G=gauss(M)
    Go=gauss(-M)
    assert phase(G)==Go
    assert B(G)==B(Go)
    cases=[ONE,word([mixed(C_t,True)]),word([mixed(C_t,True),mixed(C_t,False)]),
           word([gen(k) for k in range(DIM)]),mul(gen(10),gen(11))]
    for P in cases:
        assert B(mul(G,P))==B(mul(Go,phase(P)))
    if any(weights): assert phase(G)!=G  # missing Gaussian sign mutation
    den=B(G)
    if den:
        for P in cases:
            assert s.cancel(B(mul(G,P))/den)==s.cancel(B(mul(Go,phase(P)))/B(Go))
    else:
        # Saturating insertion remains nonzero even if vacuum vanishes.
        assert B(mul(G,cases[3]))==1
    print("rank",M.rank(),"vacuum",den,"same-source numerator/denominator checks",len(cases))
print("PASS: exact finite polynomial checks; no physical claim or inverse used")
