#!/usr/bin/env python3
"""Exact incidence, full-spin and combinatorial checks for Hessian supplier."""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product, permutations
from math import factorial
from pathlib import Path
import json
import sympy as s

HERE=Path(__file__).resolve().parent


def path_census():
    load=defaultdict(Q)
    incidence=defaultdict(Q)
    paths=0
    for endpoint in product((-1,0,1),repeat=4):
        axes=[i for i in range(4) if endpoint[i]]
        k=len(axes)
        for order in permutations(axes):
            paths+=1
            weight=Q(1,factorial(k))
            x=[0]*4
            for axis in order:
                nxt=x.copy();nxt[axis]+=endpoint[axis]
                tail=tuple(x) if endpoint[axis]>0 else tuple(nxt)
                edge=(tail,axis)
                load[edge]+=k*weight
                incidence[edge]+=weight
                x=nxt
            assert tuple(x)==endpoint
    assert len(load)==216
    assert paths==633
    assert max(load.values())==27
    assert sum(load.values())==648
    assert max(incidence.values())<=27
    return {'endpoints':81,'shortest_paths':paths,'internal_positive_edges':len(load),
            'maximum_length_weighted_load':str(max(load.values())),
            'total_length_weighted_load':str(sum(load.values())),
            'root_edges_attain_27':sum(v==27 for v in load.values()),
            'all_path_weights_rational':True}


def spin_and_color():
    pauli=(s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1))
    gamma=(s.kronecker_product(pauli[2],s.eye(2)),)+tuple(
        -s.kronecker_product(pauli[1],p) for p in pauli)
    A=s.Matrix([[0,0,0],[0,0,-1],[0,1,0]])
    assert s.trace(A.T*A)==2
    I=s.eye(4)
    W=s.zeros(24);G=s.zeros(24);D=s.zeros(24)
    W[:12,12:]=-s.kronecker_product(I,A)/2
    W[12:,:12]=s.kronecker_product(I,A)/2
    G[:12,12:]=s.kronecker_product(gamma[0],A)/2
    G[12:,:12]=s.kronecker_product(gamma[0],A)/2
    D=W+G
    assert s.trace(W.conjugate().T*W)==4
    assert s.trace(G.conjugate().T*G)==4
    assert s.trace(W.conjugate().T*G)==0
    assert s.trace(D.conjugate().T*D)==8
    assert D.rank()==8
    for g in gamma:assert s.trace(g)==0
    assert Q(2,3)<=Q(25,36)
    return {'complete_spin':4,'complete_adjoint_color':3,'hopping_endpoint_dimension':24,
            'Pauli_unit_adjoint_HS_squared':2,
            'Wilson_scalar_derivative_HS_squared':4,
            'Wilson_Clifford_derivative_HS_squared':4,
            'Wilson_total_derivative_HS_squared':8,
            'Wilson_single_link_derivative_rank':8,
            'spin_scalar_Clifford_inner_product':0}


def partitions(n):
    if n==0:
        yield []
        return
    for previous in partitions(n-1):
        yield previous+[[n-1]]
        for j in range(len(previous)):
            yield [block+([n-1] if k==j else []) for k,block in enumerate(previous)]


def stirling(n,k):
    if n==k==0:return 1
    if k<=0 or k>n:return 0
    rows=[0]*(k+1);rows[0]=1
    for _ in range(n):
        rows=[0]+[j*rows[j]+rows[j-1] for j in range(1,k+1)]
    return rows[k]


def jets_and_constants():
    for n in range(2,8):
        total=defaultdict(int);same=defaultdict(int)
        for p in partitions(n):
            k=len(p);total[k]+=1
            if any(0 in b and 1 in b for b in p):same[k]+=1
        for k in range(1,n+1):
            assert total[k]==stirling(n,k)
            assert same[k]==stirling(n-1,k)
    firstHS=Q(8,3)
    secondQ=Q(8,9)*27
    secondGram=2*secondQ+2*firstHS
    secondL=8+secondGram
    assert secondGram==Q(160,3) and secondL==Q(184,3)
    Hess=Q(1,2)*(108*secondL+108**2*32)
    gradient=Q(1,2)*108*32
    chart=Hess+gradient/2
    assert Hess==189936 and gradient==1728 and chart==190800
    bounds={}
    for r in range(2,8):
        bound=Q(0)
        for k in range(1,r+1):
            same=stirling(r-1,k)
            separate=stirling(r,k)-same
            term=Q(184,3)*2**(k-1)*same+Q(32)*Q(2)**(k-2)*separate
            bound+=factorial(k-1)*108**k*term
        bound*=Q(8**(r-2),2)
        bounds[str(r)]=str(bound)
    assert bounds['2']=='189936'
    return {'Q_first_HS_squared':str(firstHS),'Q_second_trace_norm':str(secondQ),
            'Q_Gram_second_trace_norm':str(secondGram),'L_second_trace_norm':str(secondL),
            'L_first_HS_squared_bound':32,'log_Pfaffian_Hessian':str(Hess),
            'single_link_gradient':str(gradient),'exponential_chart_Hessian':str(chart),
            'ordered_partition_counts_checked_through':7,'ordered_jet_bounds':bounds}


def spatial_and_good_payment():
    r=Q(1728,1729)
    geom=((1+r)/(1-r))**4
    assert geom==3457**4
    prefactor=Q(1,2)*216**2*32
    assert prefactor==746496
    spatial=prefactor/r**4*geom
    gauge_den=13632*28*10**6*480**3
    assert (13632*spatial)**7<=gauge_den**16
    assert (13632*190800)**7<=gauge_den**16
    eta=Q(1,6979584000)
    c=Q(1,6816)
    assert eta<=Q(1,40)
    assert eta<=Q(1,4*1729)
    assert 6400*40*eta==c/4
    return {'two_set_Hessian_prefactor':str(prefactor),
            'weighted_block_Hessian_price':str(spatial),
            'four_dimensional_geometric_sum':str(geom),
            'pure_gauge_payment_integer':str(gauge_den),
            'chart_price_paid_by_pure_gauge_domain':True,
            'spatial_price_paid_by_pure_gauge_domain':True,
            'GOOD_curvature':str(c),'GOOD_covariance_prefactor':str(2/c),
            'GOOD_coarse_cell_exponent':str(eta),
            'gauge_commutator_exact_budget':str(c/4)}


def main():
    report={'arithmetic':'exact rational and Gaussian-integer arithmetic',
            'path_census':path_census(),'spin_color':spin_and_color(),
            'matrix_jets':jets_and_constants(),
            'spatial_and_GOOD_payment':spatial_and_good_payment(),
            'all_checks_passed':True,
            'scope':['All-compact actual centered raw-Q determinant supplier',
                     'Actual canonical81-path-kernel GOOD law at identity coarse background',
                     'No identification with the distinct October likelihood kernel',
                     'No uncontrolled GOOD/full normalization comparison',
                     'No B08 or C15 completion']}
    out=json.dumps(report,indent=2)+'\n'
    (HERE/'centered_hessian_certificate.json').write_text(out)
    print(out)


if __name__=='__main__':main()
