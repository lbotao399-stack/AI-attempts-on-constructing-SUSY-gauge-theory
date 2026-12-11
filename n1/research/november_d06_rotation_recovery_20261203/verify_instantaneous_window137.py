#!/usr/bin/env python3
"""Exact finite audits of the actual source dependencies, open-arc frame order,
two-sided instantaneous Gram identity, geometric bin coverage and moment truncations.
Not a simulation of the full Wilson measure or a proof of the cutoffs' rates."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import Counter
from hashlib import sha1
from math import comb
from random import Random
import sympy as s
here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
src='n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md'
slab='n1/research/continuum_20261124/all_slab_majorana_transfer.md'
sub='n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md'
pins=[
(src,'75324f1cb1179284b54652d2eb2dc8f16e2087a5',None),
(slab,'e43f6139774cd87ca54f764fa8f9705667c8726c',None),
(sub,'f2f17d338387bba7ef075c905fcffe116fae9151',None),
('haar_ball_wilson_graphs.md','be4e1b97b58210697fd03a5f1034b26dd486e17d','d06_haar_balls_r74'),
('original_electric_spin_exponential_moments.md','e51c0833e60f793290b59e3047ee3a8de7168916','r97_research'),
('electric_fsum_lead113.md','1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b','r113_research'),
('sandwich117.md','e91501096e72978cbbaed5c09857360d7c7a5d45','r117_research'),
('flip117.md','2f262908c32852321d5754cd941755124641bc73','r117_research'),
('ward127.md','b2632951aa62365ef79267b0f9095ae3464ac8be','r127_research'),
('physical_tangent135.md','5ce06f93e14920da28523e5bf823a72d3ac6d4fa','r135_research'),
('charged_gram136.md','e6219c249cee8ee7da9c8d82ed39b19a4d770c14','r136_research')]
def blob(b): return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def find_pin(n,h,alias):
    p=Path(n) if '/' in n else scope/n
    if here.parent.parent.parent.joinpath('n1/research').is_dir():
        # Submitted location: require the actual repository path exactly.
        candidates=[here.parent.parent.parent/p]
    else:
        root=here.parent
        candidates=[here/n,root/p]+([root/alias/n] if alias else [])
        for y in ['r137_leads/replay_repo','r136_leads/replay_repo','r135_leads/replay_repo','r134_leads/replay_repo','r131_leads/historical']:
            candidates.append(root/y/p)
    assert any(x.is_file() and blob(x.read_bytes())==h for x in candidates),(p,h)
for rec in pins: find_pin(*rec)
counts=Counter(pins=len(pins))
# Signed permutation SO(3) matrices are actual adjoint rotations of SU(2).
X=s.Matrix([[1,0,0],[0,0,-1],[0,1,0]])
Y=s.Matrix([[0,0,1],[0,1,0],[-1,0,0]])
Rng=Random(137300)
for t in range(2,11):
    for j in range(6):
        G=[s.eye(3)]
        U=[Rng.choice([X,Y,X.T,Y.T]) for z in range(t)]
        G[0]=Rng.choice([X,Y,X*Y])
        for u in U: G.append(G[-1]*u)
        path=s.eye(3)
        for u in U: path=path*u
        v=s.Matrix([Rng.randrange(-3,4) for z in range(3)])
        w=s.Matrix([Rng.randrange(-3,4) for z in range(3)])
        assert (G[0]*v).dot(G[-1]*w)==v.dot(path*w)
        assert G[0].T*G[-1]==path
        counts['endpoint_frame']+=1
# Deterministic original carrier pattern: k P k commutes with K, two distinct
# kernel insertions with uncontracted charged half kept; no false projector.
D=s.diag(2,2,1); K=D**2
P=s.Matrix([[0,1,0],[-1,0,0],[0,0,0]])
C=s.Matrix([[3,1,1],[1,4,2],[1,2,6]])
L=D*C*D
for N in range(5,14):
    for t in range(1,N-1):
        raw=(L**(N-t)*P.T*L**t*P).trace()
        # Two marked temporal K's alternating with untouched spatial C's.
        form=(C*(K*C)**(N-t-1)*(K*P.T)*C*(K*C)**(t-1)*(K*P)).trace()
        assert raw==form
        counts['distinct_electric_kernels']+=1
# Exact geometric threshold and signed Gram reconstruction; no p_i / p_j
# factors. All values rational; strict external pairs may cross adjacent bins.
a=Q(4,5); top=Q(1); bsize=18; Lfac=a**9; inner=a**2
ext=sorted(set(a**b*f for b in range(7) for f in [Q(1),Q(17,20),Q(9,10)]),reverse=True)
internal=[a**k*f for k in range(bsize) for f in [Q(1),Q(7,8)]]
def which(x):
    for b in range(100):
        if a**(b+1)<x<=a**b: return b
    raise AssertionError(x)
rows=[[Q(Rng.randrange(-3,4),Rng.randrange(1,5)) for _ in internal] for x in ext]
def mask(x,y):
    rb=a**which(x)
    return -1 if y<Lfac*rb else 1 if y>inner*rb else 0
for ii,x in enumerate(ext):
    for jj,y in enumerate(ext):
        if not a*x<=y<x: continue
        assert 0<=which(y)-which(x)<=1
        orig=keep=lo=hi=Q(0)
        for k,m in enumerate(internal):
            g=rows[ii][k]*rows[jj][k]; orig+=g
            mi=mask(x,m); mj=mask(y,m)
            if not mi and not mj: keep+=g
            if mj==1:
                lo+=g
                assert m>=a**3*x
            if mi==-1: hi+=g
            assert not (mi==-1 and mj==1)
            if mi==0: assert Lfac*x<=m<=a*x
        assert orig-keep==lo+hi
        counts['two_bin_gram_pairs']+=1
for ix in range(0,20,3):
    x=ext[ix]; p=Q(Rng.randrange(1,5),6)
    for t in [1,2,3,7]:
        M=sum(p*(m/x)**t*rows[ix][k]**2 for k,m in enumerate(internal))
        selected=sum(p*rows[ix][k]**2 for k,m in enumerate(internal) if m>=a**3*x)
        assert selected*(a**3)**t<=M
        term=sum(p*(m/x)**t*(m/x)*rows[ix][k]**2 for k,m in enumerate(internal))
        assert term==sum(p*(m/x)**(t+1)*rows[ix][k]**2 for k,m in enumerate(internal))
        counts['positive_heat_and_shift']+=1
# Positive character expansion: 2^n dimensions and allowed spins in the
# nth tensor power, exactly the PW majorant used for the Haar marked kernel.
for n in range(37):
    weights=[(n-2*k,comb(n,k)-(comb(n,k-1) if k else 0)) for k in range(n//2+1)]
    assert sum((j+1)*c for j,c in weights)==2**n
    for k in range(5):
        assert sum((j+1)*c*(1+j)**k for j,c in weights)<=2**n*(1+n)**k
        counts['character_majorant']+=1
# Projection cap difference: noncommuting site mark, both pieces essential.
for _ in range(25):
    A=s.Matrix([[Rng.randrange(-4,5) for _ in range(4)] for __ in range(4)])
    B=A.T*A; E=s.diag(1,0,0,1); I=s.eye(4)
    assert B-E*B*E==(I-E)*B+E*B*(I-E)
    counts['spin_cap']+=1
print('PASS',dict(counts))
