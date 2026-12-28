#!/usr/bin/env python3
"""Exact source-sewing algebra; finite controls are not original gauge integrals."""
from fractions import Fraction as Q
from math import comb
from functools import lru_cache
import json


def eye(n): return [[Q(i == j) for j in range(n)] for i in range(n)]
def zeros(n): return [[Q(0) for _ in range(n)] for _ in range(n)]
def add(a,b): return [[x+y for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def scale(c,a): return [[c*x for x in ar] for ar in a]
def mul(a,b): return [[sum(x*y for x,y in zip(ar,bc)) for bc in zip(*b)] for ar in a]
def prod(*args):
    a=args[0]
    for b in args[1:]: a=mul(a,b)
    return a

def inverse(a):
    n=len(a); unit=eye(n); a=[row[:]+unit[i] for i,row in enumerate(a)]
    for c in range(n):
        p=next(i for i in range(c,n) if a[i][c])
        a[c],a[p]=a[p],a[c]; v=a[c][c]; a[c]=[x/v for x in a[c]]
        for i in range(n):
            if i != c and a[i][c]:
                v=a[i][c]; a[i]=[x-v*y for x,y in zip(a[i],a[c])]
    return [row[n:] for row in a]

def det(a):
    a=[row[:] for row in a]; n=len(a); ans=Q(1)
    for c in range(n):
        p=next(i for i in range(c,n) if a[i][c])
        if p != c: a[c],a[p]=a[p],a[c]; ans=-ans
        v=a[c][c]; ans*=v
        for i in range(c+1,n):
            if a[i][c]:
                fac=a[i][c]/v; a[i]=[x-fac*y for x,y in zip(a[i],a[c])]
    return ans

def block(a,I,J): return [[a[i][j] for j in J] for i in I]
def embed(a,I):
    out=zeros(6)
    for i,ii in enumerate(I):
        for j,jj in enumerate(I): out[ii][jj]=a[i][j]
    return out

def average(items):
    out=zeros(2)
    for p,a in items: out=add(out,scale(p,a))
    return out


def pfaffian_function(a):
    @lru_cache(None)
    def pf(mask):
        if not mask: return Q(1)
        low=mask & -mask; i=low.bit_length()-1; rem=mask^low
        answer=Q(0); pos=0; current=rem
        while current:
            bit=current & -current; j=bit.bit_length()-1
            if a[i][j]: answer+=(-1 if pos%2 else 1)*a[i][j]*pf(rem^bit)
            pos+=1; current^=bit
        return answer
    return pf


def majorana(a):
    n=len(a); out=zeros(2*n)
    for i in range(n):
        for j in range(n): out[i][n+j]=a[i][j]; out[n+j][i]=-a[i][j]
    return out


# Noncommuting six-mode Dirac fixture with positive Hermitian part.
# The normalized Pfaffian of [[0,D],[-D^T,0]] equals det(D).
Aidx,Bidx=[0,1],[2,3]
D0=scale(Q(4),eye(6))
entries={(0,1):1,(0,2):1,(0,3):2,(0,4):1,(0,5):0,
         (1,2):0,(1,3):1,(1,4):-1,(1,5):1,(2,3):1,
         (2,4):1,(2,5):2,(3,4):2,(3,5):-1,(4,5):1}
for (i,j),v in entries.items(): D0[i][j],D0[j][i]=Q(v),Q(-v)
VE=[[Q(1),Q(2)],[Q(-1),Q(1)]]
VF=[[Q(2),Q(-1)],[Q(1),Q(1)]]
C0=inverse(D0)
Caa,Cbb=block(C0,Aidx,Aidx),block(C0,Bidx,Bidx)
K,Kback=block(C0,Aidx,Bidx),block(C0,Bidx,Aidx)
I=eye(2)
full_mask=(1<<12)-1
pf_normalizer=pfaffian_function(majorana(eye(6)))(full_mask)
assert pf_normalizer == -1
pfaffian_checks=cofactor_checks=0
cache={}
for u in range(3):
    for v in range(3):
        eu,fv=scale(Q(u),VE),scale(Q(v),VF)
        D=add(add(D0,embed(eu,Aidx)),embed(fv,Bidx))
        Ce=inverse(add(D0,embed(eu,Aidx)))
        Cf=inverse(add(D0,embed(fv,Bidx)))
        C=inverse(D); Cab=block(C,Aidx,Bidx)
        L=inverse(add(I,mul(Caa,eu)))
        R=inverse(add(I,mul(fv,Cbb)))
        T=mul(fv,inverse(add(I,mul(Cbb,fv))))
        assert L == add(I,scale(-1,mul(block(Ce,Aidx,Aidx),eu)))
        assert R == add(I,scale(-1,mul(fv,block(Cf,Bidx,Bidx))))
        lead=prod(L,K,R)
        rem=prod(L,K,T,Kback,eu,Cab)
        assert Cab == add(lead,rem)
        # Source matrices depend exclusively on their own parameter.
        aa=[[Q(1+u),Q(2)],[Q(-1),Q(3+u)]]
        bb=[[Q(2+v),Q(-1)],[Q(1),Q(1+v)]]
        source,source_lead,source_rem=prod(aa,Cab,bb),prod(aa,lead,bb),prod(aa,rem,bb)
        assert source == add(source_lead,source_rem)
        weight=det(D)
        assert weight > 0
        pf=pfaffian_function(majorana(D))
        raw_pf=pf(full_mask)
        assert raw_pf/pf_normalizer == weight
        pfaffian_checks+=1
        for ia,aa_index in enumerate(Aidx):
            for jb,bb_index in enumerate(Bidx):
                ii,jj=bb_index,6+aa_index
                minor=pf(full_mask^(1<<ii)^(1<<jj))
                assert (-1)**(ii+jj)*minor/raw_pf == -Cab[ia][jb]
                cofactor_checks+=1
        cache[u,v]={'w':weight,'C':Cab,'L':L,'R':R,'T':T,'lead':lead,'rem':rem,
                    'a':aa,'b':bb,'source':source,'sl':source_lead,'sr':source_rem}
assert cache[1,1]['rem'] != zeros(2)
assert cache[1,1]['C'] != cache[1,1]['lead']
wrong_order=prod(cache[1,1]['L'],cache[1,1]['R'],K)
assert wrong_order != cache[1,1]['lead']


# Exact normalized full-Pfaffian finite law and reference product identity.
ZE=sum(cache[u,0]['w'] for u in range(3))
ZF=sum(cache[0,v]['w'] for v in range(3))
Z=sum(item['w'] for item in cache.values())
nuE={u:cache[u,0]['w']/ZE for u in range(3)}
nuF={v:cache[0,v]['w']/ZF for v in range(3)}
nu={(u,v):nuE[u]*nuF[v] for u,v in cache}
mu={(u,v):item['w']/Z for (u,v),item in cache.items()}
h={(u,v):item['w']*cache[0,0]['w']/(cache[u,0]['w']*cache[0,v]['w']) for (u,v),item in cache.items()}
mean_h=sum(nu[key]*h[key] for key in cache)
assert all(mu[key] == nu[key]*h[key]/mean_h for key in cache)
tv=sum(abs(mu[key]-nu[key]) for key in cache)/2
hlo,hhi=min(h.values()),max(h.values())
assert hhi > hlo
sharp_fixed_mean=(hhi-mean_h)*(mean_h-hlo)/(mean_h*(hhi-hlo))
assert tv <= sharp_fixed_mean
left=average((nuE[u],mul(cache[u,0]['a'],cache[u,0]['L'])) for u in range(3))
right=average((nuF[v],mul(cache[0,v]['R'],cache[0,v]['b'])) for v in range(3))
anchor=prod(left,K,right)
source_mu=average((mu[key],item['source']) for key,item in cache.items())
lead_nu=average((nu[key],item['sl']) for key,item in cache.items())
assert anchor == lead_nu
source_bias=average((mu[key]-nu[key],item['sl']) for key,item in cache.items())
remainder_mu=average((mu[key],item['sr']) for key,item in cache.items())
assert source_mu == add(add(anchor,source_bias),remainder_mu)
# Both errors genuinely occur; no theorem may silently delete either.
assert source_bias != zeros(2) and remainder_mu != zeros(2)
assert source_mu != anchor
assert source_mu != add(anchor,remainder_mu)
assert source_mu != add(anchor,source_bias)

# Exact source-envelope bound at the original positive endpoint.
N=600006; d=N//3-4; Btime=2592; ell=1+8*2592
assert N%3 == 0 and d == 199998 and ell == 20737
assert sum(Q(comb(Btime,j),Btime**j) for j in range(5)) > Q(100,37)
assert 2*d >= 154*(Btime+1)
envelope_relative=ell**2*(64+1444*Q(22,7)**2*N**6)*2592**2*Q(37,100)**154
assert envelope_relative < Q(1,10**12)
assert N > 9*2593

print(json.dumps({
  'status':'pass','finite_algebra_groups':2,
  'source_envelope_precision':{'mass':'1/2592','N_at_least':N,'temporal_distance_at_first_N':d,'error_over_resolvent_envelope_less_than':'1/1000000000000'},
  'anchor_relative_error_evaluated':False,
  'noncommuting_resolvent_cases':9,
  'direct_normalized_pfaffian_checks':pfaffian_checks,
  'direct_source_cofactor_checks':cofactor_checks,
  'finite_dirac_dimension':6,'finite_majorana_dimension':12,
  'both_diagonal_dressings_retained':True,
  'all_reference_pfaffian_ratios_positive':True,
  'reference_product_density_identity':'exact',
  'wrong_order_negative_control':'nonzero',
  'omitted_resolvent_remainder_control':'nonzero',
  'omitted_density_response_control':'nonzero',
  'conditional_source_anchor':'exact plus both retained errors',
  'physical_integral_evaluations':0,'new_endpoint_signs':0,
  'uses_floating_point':False,'writes':0
},indent=2,sort_keys=True))
