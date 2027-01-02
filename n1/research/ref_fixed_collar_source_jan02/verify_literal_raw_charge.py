"""Exact modular test of literal C sign and all raw ordered monomials.

This is a finite polynomial specialization test, not a universal proof.
The paired block proof is in SEAM_AND_RAW_READ.md.
"""
from functools import lru_cache
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "overlap_adjoint_20261205"))
from check_overlap_occupied_words_dec24 import (
    P, I, mat, transpose, mul, frame, wedge, loops, sign, act, read,
    charge
)

counts = Counter()
def check(label, a, b):
    assert (a-b) % P == 0, (label, a % P, b % P)
    counts[label] += 1

def pfaffian(A):
    @lru_cache(None)
    def pf(t):
        if not t: return 1
        if len(t) % 2: return 0
        return sum((-1)**(j+1)*A[t[0]][t[j]]*pf(t[1:j]+t[j+1:])
                   for j in range(1, len(t))) % P
    return pf

def raw_coeff(n, A, word, orient):
    if len(set(word))!=len(word):
        return 0
    t=tuple(j for j in range(n) if j not in word)
    # Coefficient of exterior product of the Gaussian and ordered raw word:
    # Pf(A on complement) times exact permutation sign. Gaussian even.
    order=tuple(word)+t
    inversions=sum(order[i]>order[j] for i in range(n) for j in range(i+1,n))
    return sign(inversions)*A(t)*pow(orient,-1,P)%P

for n in (4,8,12):
    full=tuple(range(n))
    C_old=mat(n,n,lambda i,j: charge(n,i,j))
    C_new=mat(n,n,lambda i,j: -charge(n,i,j))
    pfC=pfaffian(C_new)(full)
    check("orientation unchanged",pfC,pfaffian(C_old)(full))
    # n/2 even is the actual physical dimension property.
    for dep in ([0,1,2,4] if n<12 else [0,1,2]):
        W, Wbar=frame(n,dep,I),frame(n,dep,-I)
        for rank in range(0,n+1,2):
            cols=transpose(W)[:rank]
            Pi=mul(transpose(cols),transpose(Wbar)[:rank]) if rank else [[0]*n]*n
            D=mat(n,n,lambda i,j: Pi[i][j] if i<n//2 else int(i==j)-Pi[i][j])
            Kold=mul(C_old,D); Knew=mul(C_new,D)
            for i in full:
                for j in full:
                    check("literal antisymmetry",Knew[i][j],-Knew[j][i])
            old,new=pfaffian(Kold),pfaffian(Knew)
            ket=wedge(cols)
            for s in loops(n):
                fock=read(n,act(n,s,ket,1))
                rold=raw_coeff(n,old,s,pfC)
                rnew=raw_coeff(n,new,s,pfC)
                check(f"old degree {len(s)}",rold,pow(I,len(s),P)*fock)
                check(f"literal degree {len(s)}",rnew,fock)
                # Reversed ordering (all degrees); no dropping local signs.
                rev=tuple(reversed(s))
                check("literal reversed",raw_coeff(n,new,rev,pfC),read(n,act(n,rev,ket,1)))
            # Repeated raw source vanishes even when the ket is not a match.
            for i in full:
                check("repeated",raw_coeff(n,new,(i,i),pfC),read(n,act(n,(i,i),ket,1)))
print("PASS",sum(counts.values()),"exact modular checks")
for key in sorted(counts): print(key,counts[key])
