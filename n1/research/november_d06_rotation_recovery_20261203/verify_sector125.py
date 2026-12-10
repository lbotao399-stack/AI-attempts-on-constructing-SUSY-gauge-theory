"""Exact checks for the midpoint mass-sheet supplier, not Monte Carlo."""
from fractions import Fraction as F
from itertools import product

def add(a,j,c): a[j%len(a)]+=c
def mul_denom(a,l):
    L=len(a); t=[F(0)]*L
    for j,c in enumerate(a):
        add(t,j,(1+l*l)*c); add(t,j+2,-l*c); add(t,j-2,-l*c)
    return t
def geom_cmp(u,b,B):
    # Q[t,t^-1]/(t^(2B)-1); t=exp(i v/2). Compare all coarse bins at
    # once, even the excluded cos(v/2)=0 after denominator clearing.
    k=b//2; q=u*u; l=q**b; N=b*B; L=2*B
    odd=(u+1/u)/2 if b%2 else 1
    def arcs(t):return q**t+q**(N-t)
    left=[F(0)]*L
    for d in range(B):
        amp=(arcs(b*d+k)+arcs(b*d+b-k))/2
        add(left,2*d+1,amp/2); add(left,-(2*d+1),amp/2)
    rhs=[F(0)]*L
    amp=2*(1-l**B)*u**b*(1-l)*odd
    add(rhs,1,amp/2); add(rhs,-1,amp/2)
    assert mul_denom(left,l)==rhs
    # A non-midpoint Fourier phase does not pass the same identity.
    wrong=[F(0)]*L
    for d in range(B):
        amp=(arcs(b*d+k)+arcs(b*d+b-k))/2
        add(wrong,2*d,amp/2);add(wrong,-2*d,amp/2)
    assert mul_denom(wrong,l)!=rhs
    # Exact checks of the DC bound and point/box comparison, unbounded-gap
    # and low-gap samples; stricts in the example, not claimed in general.
    def sh(n):return (u**(-n)-u**n)/2
    def ch(n):return (u**(-n)+u**n)/2
    assert b*ch(b%2)/sh(b)<=ch(1)/sh(1)
    fbox=sh(b)**2/(b*sh(1)**2)
    assert b<=fbox and ch(b%2)<=ch(b)
    for y in [F(1,20),F(1,8),F(1),F(3,2)]:
        s=4*sh(b)**2
        stagger=4*b*sh(b)*ch(b%2)*(1-l**B)/(s+y)
        point=4*b*sh(b)*ch(b)*(1-l**B)/(s+y)
        box=4*fbox*sh(b)*ch(b)*(1-l**B)/(s+y)
        assert 0<stagger<=point<=box
        assert stagger/box==F(b)/fbox*ch(b%2)/ch(b)
        assert stagger<=(1-l**B)*ch(1)/sh(1)
n=0
for u,b,B in product([F(1,5),F(3,5),F(17,19),F(50,51)],[4,5,8,9,12,15,24,27],[16,18,24,36]):
    geom_cmp(u,b,B); n+=1
# Full eight-state local conditional tilt under source likelihoods which are
# measurable on adjoints. Nonzero global changes of sector distribution and of
# actual source correlations are retained intentionally.
ensemble=[]
for w in range(3):
    kk=[[1+((w+3)*(j+1)*(d+4)+(w*j+d*d+3*d))%19 for d in range(8)] for j in range(3)]
    for ds in product(range(8),repeat=3):
        weight=(w+1)*kk[0][ds[0]]*kk[1][ds[1]]*kk[2][ds[2]]
        ensemble.append((w,ds,ds[0]^ds[1]^ds[2],weight))
tilt=[1,3,8]
def hist(w,j,e,t):
    rows=[(ds,weight*(tilt[w] if t else 1)) for ww,ds,eta,weight in ensemble if ww==w]
    return F(sum(weight*((-1)**((ds[j]&e).bit_count())) for ds,weight in rows),sum(weight for ds,weight in rows))
for w,j,e in product(range(3),range(3),range(8)):
    assert hist(w,j,e,True)==hist(w,j,e,False)
def global_zero(t):
    return F(sum(weight*(tilt[w] if t else 1) for w,ds,eta,weight in ensemble if eta==0),
             sum(weight*(tilt[w] if t else 1) for w,ds,eta,weight in ensemble))
assert global_zero(True)!=global_zero(False)
print(f"{n} exact group-ring thermal combs; {4*n} dephased DC/box comparisons; 72 gated-kernel parity tilt identities; global flux countercheck: passed.")
