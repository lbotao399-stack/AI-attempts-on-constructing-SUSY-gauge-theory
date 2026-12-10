"""Independent exact audit: real-polynomial character expansion, not Laurent samples."""
from fractions import Fraction as F
from math import comb

def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return tuple(p)
def add(p, q):
    n = max(len(p), len(q))
    return trim((p[i] if i<len(p) else 0) + (q[i] if i<len(q) else 0) for i in range(n))
def sc(s, p): return trim(s*v for v in p)
def mul(p, q):
    if not p or not q: return ()
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for k, b in enumerate(q):
            out[i+k] += a*b
    return trim(out)
def diff(p): return trim(i*p[i] for i in range(1,len(p)))
def gegs(lam, n): # (k+1) C_{k+1}=2(k+lam)x C_k-(k+2lam-1) C_{k-1}
    out = [(1,), (0, 2*lam)]
    for k in range(1,n):
        u = add((0,)+sc(2*(k+lam),out[-1]), sc(-(k+2*lam-1),out[-2]))
        p = sc(F(1,k+1),u)
        assert all(t.denominator == 1 for t in p)
        out.append(tuple(int(t) for t in p))
    return out
def semicircle(p):
    return sum((F(p[2*k]*comb(2*k,k),(k+1)*4**k) for k in range((len(p)+1)//2)),F())
def coeffs(j):
    n=2*j-2
    return (F(4,(n+1)*(n+2)), F(-8,(n+2)*(n+4)), F(4,(n+4)*(n+5)))
def norm(j):
    n=2*j-2
    return F((n+1)*(n+2)*(n+4)*(n+5),720)
def weight(d,j):
    a,b,c=coeffs(j)
    r= a + (b if j+1<=d else 0) + (c if j+2<=d else 0)
    return (r, r*r*norm(j))

u=gegs(1,100); g=gegs(3,100)
sin2 = (1,0,-1); sin4 = mul(sin2,sin2); angular=F(4,45)
norm_cases=inner_cases=0
for k,p in enumerate(g):
    # Independently check the S², l=2 separated radial differential equation.
    assert add(add(mul(sin2,diff(diff(p))),sc(-7,(0,)+diff(p))),sc(k*(k+6),p)) == ()
    if k%2==0:
        j=k//2+1
        assert angular*semicircle(mul(sin4,mul(p,p))) == norm(j)
        norm_cases+=1
for d in range(1,52):
    r=sc(2,mul(u[d-1],u[d-1])) # H_d / (angular harmonic * sin² theta)
    expand=()
    ss=F()
    for j in range(1,d+1):
        c,w=weight(d,j); ss+=w
        expand=add(expand,sc(c,g[2*j-2]))
        n=2*j-2
        assert (j>d-2 or w==F(16,5*(n+1)*(n+2)*(n+4)*(n+5)))
        if j==d: assert w==F((n+4)*(n+5),45*(n+1)*(n+2))
        if j==d-1: assert w==F((n-2)**2*(n+5),45*(n+1)*(n+2)*(n+4))
        if d<=21:
            assert angular*semicircle(mul(sin4,mul(r,g[n])))==c*norm(j)
            inner_cases+=1
    assert expand==r
    assert ss==angular*semicircle(mul(sin4,mul(r,r)))
    if d>=2: assert ss==F(2,15)
assert weight(3,2)==(F(0),F(0))
print('51 exact full polynomial expansions and Parseval totals; 101 radial eigen-equations; '
      f'{norm_cases} semicircle Haar norms; {inner_cases} independently integrated overlaps; '
      'all three spectral ranges, exceptional penultimate zero and endpoint weights checked.')

# Independent full Frobenius checks, including angular l=1 skew and l=0 trace.
g2=gegs(2,103); uc=gegs(1,104)
tails=0
for d in range(2,52):
    k=2*d-1
    assert sc(2*d,uc[k])==add(g2[k],sc(-1,g2[k-2]))
    # Haar Frobenius angular skew weight sum is 2, symmetric is 2/3.
    skew_hi=F(2,4*d*d)*semicircle(mul(sin2,mul(g2[k],g2[k])))
    skew_lo=F(2,4*d*d)*semicircle(mul(sin2,mul(g2[k-2],g2[k-2])))
    assert (skew_lo,skew_hi)==(F(d-1,2*d), F(d+1,2*d))
    assert not semicircle(mul(sin2,mul(g2[k],g2[k-2])))
    w=[F(1,3)]+[F(15,2)*weight(d,j)[1] for j in range(1,d+1)]
    w[-2]+=F(1,3)+skew_lo; w[-1]+=F(1,3)+skew_hi
    assert sum(w)==3
    assert w[-1]==F(2*d+1,2*d-1)
    for cut in range(1,d):
        assert sum(w[cut:])==2+F(2,cut*(2*cut-1)*(2*cut+1))
        tails+=1
print(f'{tails} exact complete 3x3 raw Haar threshold sums; 50 independent skew splits and total norm 3.')
