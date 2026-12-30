"""Independent finite nilpotent exponential vs anchored coefficient recurrence.

All external *positions* have square-zero formal variables, even variables
commute and odd variables anticommute. Fraction arithmetic is exact.
This checks the algebraic coefficient law, not the actual physical D.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial
from collections import defaultdict

@lru_cache(None)
def submasks(m):
    ans=[0]
    if m:
        s=m
        while s:
            ans.append(s)
            s=(s-1)&m
    return tuple(ans)

def bits(m):return [k for k in range(m.bit_length()) if m>>k&1]
def parity(m,odd):return (m&odd).bit_count()%2

@lru_cache(None)
def sign(a,b,odd):
    return (-1)**sum(((b&odd)&((1<<i)-1)).bit_count() for i in bits(a&odd))
def tidy(p):return {k:v for k,v in p.items() if v}
def add(p,q):
    r=defaultdict(Q,p)
    for m,c in q.items():r[m]+=c
    return tidy(r)
def multiply(p,q,odd):
    r=defaultdict(Q)
    for a,c in p.items():
        for b,d in q.items():
            if not a&b:r[a|b]+=sign(a,b,odd)*c*d
    return tidy(r)
def expnil(D,n,odd):
    assert 0 not in D
    ans={0:Q(1)}
    power={0:Q(1)}
    for j in range(1,n+1):
        power=multiply(power,D,odd)
        ans=add(ans,{k:c/factorial(j) for k,c in power.items()})
    return ans

def law_rec(D,m,odd,mutation='good'):
    @lru_cache(None)
    def E(mask):
        if mask==0:return Q(1)
        anchor=mask&-mask
        ans=Q(0)
        for a in submasks(mask):
            if not a:continue
            if mutation!='unanchored' and not(a&anchor):continue
            b=mask^a
            sg=1 if mutation=='nosign' else sign(a,b,odd)
            ans+=sg*D.get(a,Q(0))*E(b)
        return ans
    return {t:E(t) for t in submasks(m)}
def coeffs(n,odd,cut,cross=False,allowodd=False):
    # Repeated letter values allowed: label value consists of parity and
    # side; coefficient depends on relative positions in selected *subword*.
    m=(1<<n)-1
    left=(1<<cut)-1;right=m^left
    T={}
    for t in range(1,m+1):
        if not allowodd and parity(t,odd):continue
        if not cross and t&left and t&right:continue
        ls=[(int(i>=cut),int(odd>>i&1)) for i in bits(t)]
        T[t]=Q(1+sum((j+2)*(3*a+2*b+1) for j,(a,b) in enumerate(ls))%5)
    return T

checks=0;laws=0;factors=0
mutants={}
for n in range(7):
    full=(1<<n)-1
    for parity_bits in product((0,1),repeat=n):
        odd=sum(b<<i for i,b in enumerate(parity_bits))
        # Full even D, including cross-block terms, verifies the independent
        # anchored coefficient identity before imposing diagonal support.
        DG=coeffs(n,odd,n//2,cross=True)
        EG=expnil(DG,n,odd)
        RG=law_rec(DG,full,odd)
        for t in submasks(full):
            assert EG.get(t,0)==RG[t]
            laws+=1
            assert not parity(t,odd) or RG[t]==0
        for mut in ('unanchored','nosign'):
            if mut not in mutants:
                Rbad=law_rec(DG,full,odd,mut)
                witness=next((t for t in submasks(full) if Rbad[t]!=RG[t]),None)
                if witness is not None:mutants[mut]=(n,odd,witness,RG[witness],Rbad[witness])
        for cut in range(n+1):
            left=(1<<cut)-1;right=full^left
            D=coeffs(n,odd,cut)
            ex=expnil(D,n,odd)
            E=law_rec(D,full,odd)
            for t in submasks(full):
                assert ex.get(t,0)==E[t]
                checks+=1
                assert not parity(t,odd) or E[t]==0
            for a in submasks(left):
                for b in submasks(right):
                    assert E[a|b]==E[a]*E[b]
                    factors+=1
            if 'cross' not in mutants and cut and cut<n:
                crossD=coeffs(n,odd,cut,cross=True)
                crossE=law_rec(crossD,full,odd)
                for a in submasks(left):
                    for b in submasks(right):
                        if crossE[a|b]!=crossE[a]*crossE[b]:
                            mutants['cross']=(n,odd,cut,a,b,crossE[a|b],crossE[a]*crossE[b])
                            break
                    if 'cross' in mutants:break
# Odd D generally invalidates the "E even" consequence, even if anchored law
# is used as definition, and can invalidate identification with exp(D).
n=3;odd=0b111
Dodd=coeffs(n,odd,2,cross=True,allowodd=True)
Eodd=law_rec(Dodd,(1<<n)-1,odd)
assert any(parity(t,odd) and c for t,c in Eodd.items())
mutants['odd D']=(n,odd)
assert set(mutants)=={'unanchored','nosign','cross','odd D'}
print("general even-exponent anchored coefficient checks",laws)
print("separated-exponent coefficient checks",checks,"subword factor checks",factors)
for name,ex in mutants.items():print("KILLED",name,ex)
print("PASS: exact finite nilpotent exponent algebra only")
