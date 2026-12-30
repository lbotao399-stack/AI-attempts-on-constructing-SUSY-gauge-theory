#!/usr/bin/env python3
"""Exact positional subset checks for Translations (8)-(9).
Independent bitmask/Koszul formula versus recursive remove/keep implementation;
integer Gaussian arithmetic, no floating error. Finite checks, not source bounds.
"""
from dataclasses import dataclass
from itertools import product
from collections import Counter

@dataclass(frozen=True)
class Z:
    a: int = 0
    b: int = 0
    def __add__(self, y): return Z(self.a+y.a, self.b+y.b)
    def __mul__(self, y): return Z(self.a*y.a-self.b*y.b, self.a*y.b+self.b*y.a)
    def conj(self): return Z(self.a,-self.b)
    def __bool__(self): return self != Z()
I=Z(1); M=Z(-1); ZERO=Z()
# A letter consists of a position identifier, odd flag, and side colour.
# Reflection is a formal grade-preserving letter involution for the finite
# combinatoric check; actual Target label reflection is in Lean ProductWords.
def reflect(w): return tuple((i,o,-s) for i,o,s in reversed(w))
def count(w): return sum(o for i,o,s in w)
def cross(m,n): return M if (m*n)%2 else I

def direct(w):
    for mask in product((False,True), repeat=len(w)):
        a=tuple(x for x,b in zip(w,mask) if b)
        b=tuple(x for x,b in zip(w,mask) if not b)
        inversions=sum(w[i][1]*w[j][1] for i in range(len(w)) for j in range(i+1,len(w))
                       if not mask[i] and mask[j])
        yield a,b,M if inversions%2 else I

def recursive(w):
    if not w: return [((),(),I)]
    x,*tail=w
    ss=recursive(tuple(tail))
    return [((x,)+a,b,e) for a,b,e in ss]+[(a,(x,)+b,cross(x[1],count(a))*e) for a,b,e in ss]

def coeff(w, allow_odd=False):
    if count(w)%2 and not allow_odd: return ZERO
    if not w: return I
    n=sum((j+1)*(1+i) for j,(i,o,s) in enumerate(w))
    return Z(1+n%3,1+n%2)

def make_E(allow_odd=False, mixed=False):
    # Separate left and right scalar factors for a reflected-left/right word;
    # reflected left coefficients are exactly conjugates of reversed positive.
    def E(w):
        l=tuple(x for x in w if x[2]<0)
        r=tuple(x for x in w if x[2]>0)
        if l and r and mixed and count(w)%2==0: return Z(7,2)
        return coeff(reflect(l),allow_odd).conj()*coeff(r,allow_odd)
    return E

def omega(w):
    if count(w)%2: return ZERO
    n=sum((j+1)*(3+i+2*o+s) for j,(i,o,s) in enumerate(w))
    return Z(1+n%5,n%3-1)

def val(w,E): return sumZ(e*E(a)*omega(b) for a,b,e in direct(w))
def sumZ(xs):
    ans=ZERO
    for x in xs: ans=ans+x
    return ans

def right(u,v,E,omit_shuffle=False):
    return sumZ(((I if omit_shuffle else e)*E(a)).conj()*(I if omit_shuffle else f)*E(c)*omega(reflect(b)+d)
                for a,b,e in direct(u) for c,d,f in direct(v))

count_cases=0; split_cases=0
witness={}
for n in range(5):
    for m in range(5):
        for bits in product((0,1),repeat=n+m):
            u=tuple((i,bits[i],1) for i in range(n))
            v=tuple((n+j,bits[n+j],1) for j in range(m))
            w=reflect(u)+v
            assert Counter(direct(w))==Counter(recursive(w))
            split_cases+=2**len(w)
            # Explicit reversal check, preserving mask multiplicity.
            assert Counter(direct(reflect(u)))==Counter((reflect(a),reflect(b),e*cross(count(a),count(b)))
                                                         for a,b,e in direct(u))
            E=make_E()
            l=val(w,E); r=right(u,v,E)
            assert l==r,(u,v,l,r)
            count_cases+=1
            # Deliberately violate one necessary combinatorial hypothesis each.
            mutants={
                'omit_koszul_shuffle': (l,right(u,v,E,True)),
                'allow_odd_scalar_coefficients': (val(w,make_E(True)),right(u,v,make_E(True))),
                'allow_cross_half_scalar_term': (val(w,make_E(mixed=True)),right(u,v,make_E(mixed=True))),
            }
            for name,(a,b) in mutants.items():
                if a!=b and name not in witness: witness[name]=(u,v,a,b)
# Equal letters are distinct positional choices: two identical even labels
# deleted separately leave the same word twice (not deduplicated as a set).
x=(0,0,1)
assert Counter(direct((x,x)))[((x,),(x,),I)]==2
assert Counter(direct((x,x)))==Counter(recursive((x,x)))
assert len(witness)==3,witness
print(f'PASS: {count_cases} graded word pairs, {split_cases} positional splits, exact reversal and append/congruence')
print('PASS: repeated equal labels retain mask multiplicity')
for name,w in witness.items(): print(f'KILLED {name}: u={w[0]}, v={w[1]}, left={w[2]}, right={w[3]}')
