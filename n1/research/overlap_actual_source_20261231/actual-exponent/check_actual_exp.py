#!/usr/bin/env python3
"""Exact independent checks of literal positional convolution powers,
 factorial cancellation, and finite scalar-source replacement (2),(5),(6).
Gaussian rationals; finite synthetic coefficient families, not physical data.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial

@dataclass(frozen=True)
class Z:
    re: Q = Q(0)
    im: Q = Q(0)
    def __add__(self,y): return Z(self.re+y.re,self.im+y.im)
    def __sub__(self,y): return Z(self.re-y.re,self.im-y.im)
    def __neg__(self): return Z(-self.re,-self.im)
    def __mul__(self,y): return Z(self.re*y.re-self.im*y.im,self.re*y.im+self.im*y.re)
    def scale(self,k): return Z(k*self.re,k*self.im)
    def conj(self): return Z(self.re,-self.im)
    def __bool__(self): return self!=ZERO
    def __str__(self): return f'({self.re},{self.im})'
ZERO=Z(); ONE=Z(Q(1)); NEG=Z(Q(-1))
def zs(xs):
    ans=ZERO
    for x in xs: ans=ans+x
    return ans
# Each letter is (label, odd flag). Bitmasks select positions even for equal labels.
def count(w): return sum(x[1] for x in w)
def splits(w,omit=False):
    for bits in product((0,1),repeat=len(w)):
        p=tuple(x for x,b in zip(w,bits) if b)
        q=tuple(x for x,b in zip(w,bits) if not b)
        inversions=sum(w[i][1]*w[j][1] for i in range(len(w)) for j in range(i+1,len(w))
                       if not bits[i] and bits[j])
        yield p,q,Q(-1 if inversions%2 and not omit else 1)

def conv(F,G,omit=False):
    @lru_cache(None)
    def H(w): return zs((F(p)*G(q)).scale(s) for p,q,s in splits(w,omit))
    return H

def powers(D,omit=False):
    @lru_cache(None)
    def P(w,n):
        if n==0:return ONE if not w else ZERO
        return zs((D(p)*P(q,n-1)).scale(s) for p,q,s in splits(w,omit))
    return P

def exp(D,omit=False,omit_factorial=False):
    P=powers(D,omit)
    @lru_cache(None)
    def E(w): return zs(P(w,n).scale(Q(1,1 if omit_factorial else factorial(n))) for n in range(len(w)+1))
    return E

# Direct set-partition expansion independent of power/convolution recursion.
# Each block's positions are increasing; canonical block order by first position.
@lru_cache(None)
def partitions(pos):
    if not pos: return [()]
    out=[]
    a,*t=pos
    for mask in product((0,1),repeat=len(t)):
        b=(a,)+tuple(i for i,x in zip(t,mask) if x)
        rest=tuple(i for i,x in zip(t,mask) if not x)
        out.extend((b,)+p for p in partitions(rest))
    return out

def partition_exp(D,w):
    terms=[]
    for blocks in partitions(tuple(range(len(w)))):
        a=ONE
        perm=tuple(i for b in blocks for i in b)
        inv=sum(w[i][1]*w[j][1] for k,i in enumerate(perm) for j in perm[k+1:] if i>j)
        for b in blocks:a=a*D(tuple(w[i] for i in b))
        terms.append(a.scale(Q(-1 if inv%2 else 1)))
    return zs(terms)

# Two explicit even scalar exponent coefficient families with reversal/star.
def pval(w,seed):
    if not w or count(w)%2: return ZERO
    a=sum((j+1)*(seed+i+3*o) for j,(i,o) in enumerate(w))
    b=sum((j+1)*(seed+i+3*o) for j,(i,o) in enumerate(reversed(w)))
    return Z(Q(1+(a+b)%5),Q(a-b))
C=lambda w:pval(w,1)
PC=lambda w:pval(w,4)
D=lambda w:C(w)-PC(w)
# Arbitrary spectator source: nonunit empty, odd coefficients allowed.
Zns=lambda w:Z(Q(2+sum(i+o for i,o in w)%5),Q(1+len(w)%3))
E=exp(D); EC=exp(C); EPC=exp(PC)
Zold=conv(exp(lambda w:-C(w)),Zns)
Znew=conv(exp(lambda w:-PC(w)),Zns)
Zcorrected=conv(E,Zold)
P=powers(C)
# Source finite product identity with corrected C-PC, not C+PC.
wrongDelta=conv(exp(lambda w:C(w)+PC(w)),Zold)
noFact=conv(exp(D,omit_factorial=True),Zold)
noKoszul=exp(C,omit=True)
# Source of a nonzero D slot can be odd only in deliberately invalid test.
odd=lambda w: ONE if len(w)==1 else ZERO
Podd=powers(odd)
mutants={}; pairs=0; powerchecks=0
for n in range(6):
    for bits in product((0,1),repeat=n):
        w=tuple((i,b) for i,b in enumerate(bits))
        assert EC(w)==partition_exp(C,w)
        assert E(w)==partition_exp(D,w)
        assert exp(lambda x:C(x)+PC(x))(w)==conv(EC,EPC)(w)
        assert EC(tuple(reversed(w)))==EC(w).conj()
        assert Znew(w)==Zcorrected(w)
        assert P(w,n+1)==ZERO
        if w:
            a,t=w[0],w[1:]
            for k in range(n):
                anchor=zs((C((a,)+p)*P(q,k)).scale(s) for p,q,s in splits(t))
                assert P(w,k+1)==anchor.scale(Q(k+1))
                powerchecks+=1
                # Odd exponent invalidates ordinary derivative factorial counting.
                bad=zs((odd((a,)+p)*Podd(q,k)).scale(s) for p,q,s in splits(t)).scale(Q(k+1))
                if Podd(w,k+1)!=bad and 'odd_D_Leibniz' not in mutants:
                    mutants['odd_D_Leibniz']=(w,Podd(w,k+1),bad)
        checks={'omit_factorial':(Znew(w),noFact(w)),
                'omit_Koszul':(EC(w),noKoszul(w)),
                'wrong_scalar_change_sign':(Znew(w),wrongDelta(w))}
        for key,(a,b) in checks.items():
            if a!=b and key not in mutants:mutants[key]=(w,a,b)
        pairs+=1
# Positional rather than label-set nilpotence and factorial multiplicity.
x=(8,0); repeatD=lambda w:Z(Q(2)) if len(w)==1 else ZERO
assert exp(repeatD)((x,x))==Z(Q(4))
assert exp(repeatD)((x,))==Z(Q(2))
mutants['deduplicate_equal_labels']=((x,x),exp(repeatD)((x,x)),exp(repeatD)((x,)))
constD=lambda w:ONE if not w else ZERO
assert powers(constD)((),1)==ONE # destroys nilpotence above length zero
mutants['nonzero_D_empty']=((),ZERO,powers(constD)((),1))
# Averaging scalar exponents is different from averaging full exponentials.
# Two translates with opposite single-label scalar coefficients; average D=0.
a=(0,0); b=(1,0)
Dplus=lambda w: ONE if len(w)==1 else ZERO
Dminus=lambda w:-Dplus(w)
avgD=lambda w:(Dplus(w)+Dminus(w)).scale(Q(1,2))
true=exp(avgD)((a,b))
naive=(exp(Dplus)((a,b))+exp(Dminus)((a,b))).scale(Q(1,2))
assert true!=naive
mutants['average_full_expectation_not_exponent']=((a,b),true,naive)
assert len(mutants)==7,mutants
print(f'PASS: {pairs} exact Gaussian-rational ordered words; set partitions vs powers/factorials, additive exponential, reflection conjugacy, source replacement with nonunit/odd spectator.')
print(f'PASS: {powerchecks} head-power factorial multipliers; nilpotence checked, duplicate labels distinguished.')
for key,(w,a,b) in mutants.items():print(f'KILLED {key} word={w}: expected={a} mutant={b}')
