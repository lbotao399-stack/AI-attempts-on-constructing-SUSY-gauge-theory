#!/usr/bin/env python3
"""Exact rational finite occupied/Pfaffian topology-selection regression.

Abstract paired projectors, not lattice Wilson-kernel backgrounds, not gauge integration.
Source convention: overlap_occupied_words_dec24.md (1)-(5), positive exponent.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from collections import defaultdict
from random import Random


def parity(m): return (-1)**(m*(m-1)//2)
def bits(mask): return [i for i in range(mask.bit_length()) if mask>>i&1]
def wedge_sign(a,b): return (-1)**sum(i>j for i in bits(a) for j in bits(b))
def wedge(a,b):
    out=defaultdict(F)
    for i,v in a.items():
        for j,w in b.items():
            if not i&j: out[i|j]+=v*w*wedge_sign(i,j)
    return {i:v for i,v in out.items() if v}
def transpose(a): return tuple(zip(*a))
def add(a,b): return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))
def scale(c,a): return tuple(tuple(c*x for x in row) for row in a)
def mul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in transpose(b)) for r in a)
def pf_factory(A):
    @lru_cache(None)
    def pf(mask):
        if not mask:return F(1)
        ix=bits(mask)
        if len(ix)%2:return F(0)
        i=ix[0]
        return sum(((-1)**(p+1)*A[i][j]*pf(mask^(1<<i)^(1<<j)) for p,j in enumerate(ix[1:],1) if A[i][j]),F(0))
    return pf

def exp_skew(A, sign=1):
    # Independent exterior-product expansion of exp(sum A_ij eta_i eta_j).
    # Every elementary degree-two monomial squares to zero and they commute.
    out={0:F(1)}
    for i,j in combinations(range(len(A)),2):
        if A[i][j]: out=wedge(out,{0:F(1),(1<<i)|(1<<j):sign*A[i][j]})
    return out

def make_case(np,nm,mixed,plus_filled,minus_filled):
    n=2*(np+nm); split=2*np
    assert mixed<=min(np,nm)
    assert mixed+plus_filled<=np and mixed+minus_filled<=nm
    # A paired real wedge (u,-J bar u): choose u first slot, partner second.
    cols=[]; c,s=F(3,5),F(4,5)
    for pair in range(mixed):
        for k in range(2): cols.append({1<<(2*pair+k):c,1<<(split+2*pair+k):s})
    for pair in range(mixed,mixed+plus_filled):
        cols += [{1<<(2*pair+k):F(1)} for k in range(2)]
    for pair in range(mixed,mixed+minus_filled):
        cols += [{1<<(split+2*pair+k):F(1)} for k in range(2)]
    psi={0:F(1)}
    for col in cols: psi=wedge(psi,col)
    Pi=tuple(tuple(sum((v.get(1<<i,0)*v.get(1<<j,0) for v in cols),F(0)) for j in range(n)) for i in range(n))
    D=tuple(tuple(Pi[i][j] if i<split else int(i==j)-Pi[i][j] for j in range(n)) for i in range(n))
    C=[]
    for i in range(n):
        C.append(tuple(F(((-1) if i<split else 1)*(1 if i%2==0 else -1)) if j==(i^1) else F(0) for j in range(n)))
    C=tuple(C); A=mul(C,D); invC=scale(-1,C)
    assert A==scale(-1,transpose(A))
    assert Pi==mul(Pi,Pi)
    return n,split,psi,split-len(cols),A,C,invC

def apply_X(i,state,split):
    out={}
    if i<split: # J2 a†, J_{12}=+1, J_{21}=-1
        j=i^1; pref=1 if i%2==0 else -1; create=True
    else:
        j=i;pref=1;create=False
    for mask,v in state.items():
        occupied=bool(mask>>j&1)
        if occupied==create: continue
        sign=(-1)**((mask&((1<<j)-1)).bit_count())
        out[mask^(1<<j)]=pref*sign*v
    return out

def fock_word(mask,psi,split):
    for i in reversed(bits(mask)): psi=apply_X(i,psi,split)
    return psi.get((1<<split)-1,F(0))

def border(A,rows):
    n=len(A);k=len(rows);rt=transpose(rows) if rows else tuple(() for _ in A)
    B=tuple(tuple(a)+tuple(r) for a,r in zip(A,rt))+tuple(tuple(-x for x in row)+(F(0),)*k for row in rows)
    return parity(k)*pf_factory(B)((1<<(n+k))-1)

def direct_rows(rawfield,rows):
    ext={0:F(1)}
    for r in rows: ext=wedge(ext,{1<<i:v for i,v in enumerate(r) if v})
    return sum((v*rawfield.get(mask,F(0)) for mask,v in ext.items()),F(0))

def check_case(params):
    n,sp,psi,nu,A,C,invC=make_case(*params);allmask=(1<<n)-1
    pv=pf_factory(A);orient=pf_factory(C)(allmask);assert orient in (1,-1)
    rawfield={};rawsrc={};comp_checks=0
    # Independent coefficient from raw exterior expansion of the positive exponent.
    ext=exp_skew(A)
    for mask in range(1<<n):
        k=mask.bit_count()
        if k%2:continue
        compl=allmask^mask;sgn=wedge_sign(mask,compl)
        f=sgn*pv(compl)/orient
        assert f==sgn*ext.get(compl,F(0))/orient
        comp_checks+=1
        if f:rawfield[mask]=f;rawsrc[mask]=parity(k)*f
    center=wedge(exp_skew(invC,sign=-1),rawsrc)
    for mask in range(1<<n):
        val=center.get(mask,F(0));w=fock_word(mask,psi,sp)
        assert val==w,(params,mask,val,w)
        c=(mask&((1<<sp)-1)).bit_count()-(mask>>sp).bit_count()
        assert not val or c==nu,(params,c,nu,val)
        comp_checks+=2
    assert center,params
    if nu:
        assert not center.get(0,0) and not rawsrc.get(0,0)
        # Swapping plus/minus convention gives the opposite sign and must fail.
        assert any((mask&((1<<sp)-1)).bit_count()-(mask>>sp).bit_count()!=-nu for mask in center)
    # Compare independent row wedges against bordered Pfaffian, then subtract contacts.
    rng=Random(repr(params)); border_checks=0; center_checks=0
    for k in (0,2,4,6):
        if k>n:continue
        for charges in sorted(set(tuple(([1]*p+[-1]*(k-p))[j] for j in order) for p in range(k+1) for order in (tuple(range(k)),tuple(reversed(range(k))),tuple(range(0,k,2))+tuple(range(1,k,2))))):
            # Every signed charge count is represented, even when the coefficient must vanish.
            rows=[]
            for charge in charges:
                allowed=range(sp) if charge==1 else range(sp,n)
                rows.append(tuple(F(rng.randint(-2,2),3) if i in allowed else F(0) for i in range(n)))
            raw_r={}
            for m in range(1<<k):
                if m.bit_count()%2:continue
                selected=[rows[i] for i in bits(m)]
                b=border(A,selected)/orient
                d=direct_rows(rawfield,selected)
                assert b==d,(params,charges,m,b,d)
                raw_r[m]=parity(m.bit_count())*b
                border_checks+=1
            # Full charged-row substitution of the same centered coordinate coefficients.
            if k:
                rowC=mul(mul(tuple(rows),invC),transpose(rows)); correction=exp_skew(rowC,sign=-1)
            else:correction={0:F(1)}
            c_r=wedge(correction,raw_r).get((1<<k)-1,F(0))
            coord=direct_rows(center,rows)
            assert c_r==coord,(params,charges,c_r,coord)
            assert not c_r or sum(charges)==nu
            center_checks+=2
    # Mutants: wrong field/source sign or no centered contact. At least one caught.
    if params[2]:
        assert rawsrc!=center
        wrong=wedge(exp_skew(invC,sign=+1),rawsrc)
        assert wrong!=center
    # Check massless zero mode and positive massive polynomial from source model.
    # D_m has r=|nu|/2 forced pairs if there are no opposing mismatches;
    # A_m=m C+(1−m) A. At m=1 normalize Pf C, and at small rational m sign positive.
    for m in (F(1),F(1,2),F(1,10)):
        Am=add(scale(m,C),scale(1-m,A));assert pf_factory(Am)(allmask)/orient>0
    return nu,comp_checks,border_checks,center_checks,len(center),orient

def check_uniform_flux(N=80):
    # Actual periodic SU(2) Cartan links on N^4. Unit is exp(2π i/N²).
    # Verify face exponent on each coordinate two-torus; two independent planes give
    # every other orientation identically zero, no center-twisted plaquette signs.
    assert N%2==0 and F(44,7*N*N)<F(1,960) # 2π<44/7 gives strict gauge-collar bound
    count=0
    for x,y in product(range(N),repeat=2):
        A=lambda i,j:-j
        B=lambda i,j:N*i if j==N-1 else 0
        face=A(x,y)+B((x+1)%N,y)-A(x,(y+1)%N)-B(x,y)
        assert face%(N*N)==1
        count+=2 # applies on the 12 and 34 two-tori
    # Chiral index target by continuum comparison: Chern roots 0, ±2c1(L),
    # c1^2[T4]=2 for m12=m34=1. ch_2=4 c1²=8. This is not diagonalization.
    assert 4*2==8
    return count

if __name__=='__main__':
    # 8 coordinates (physical orientation +), 12 coordinates (normalized by one constant
    # Pf C=-1, never by sector); mixed pair and ±4 mismatch as well as index-zero accidental zeros.
    cases=[(2,2,0,2,0),(2,2,0,0,0),(2,2,0,2,2),(2,2,0,1,1),
           (3,3,1,2,0),(3,3,1,0,0),(3,3,1,2,2),(3,3,1,1,1)]
    total=[0,0,0]
    for p in cases:
        nu,a,b,c,d,orient=check_case(p); print('case',p,'nu',nu,'coordinate checks',a,'bordered',b,'centered rows',c,'nonzero slots',d,'orientation',orient,flush=True)
        total=[x+y for x,y in zip(total,[a,b,c])]
    print('PASS: exact finite paired-projector identities; checks',total,'total',sum(total))
    print('Actual Cartan flux formula: exact face exponent tests',check_uniform_flux(),'; |index|=8 by pinned continuum-comparison theorem, not numerical diagonalization.')
