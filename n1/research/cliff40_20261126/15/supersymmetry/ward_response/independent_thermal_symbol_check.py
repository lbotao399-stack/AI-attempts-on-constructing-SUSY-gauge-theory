#!/usr/bin/env python3
"""Separate exact review of the complete thermal quadratic clover symbol.

Reviewer: ChatGPT, GPT-6 Astra Pro, determinant_curvature agent.
Human operator: Li Botao. 25 November 2026, America/Los_Angeles.
This same-model-family AI review is not human or formal verification.
N=3 is an auxiliary finite control, not the original N>=6 mass prescription.
"""
import sympy as s
from itertools import combinations, product

pauli=(s.Matrix([[0,1],[1,0]]),
       s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1))
gamma=(s.kronecker_product(pauli[2],s.eye(2)),)+tuple(
    -s.kronecker_product(pauli[1],x) for x in pauli)
planes=list(combinations(range(4),2))
raw=[]
for mu,nu in planes:
    m,n=mu+1,nu+1
    paths=((m,n,-m,-n),(n,-m,-n,m),
           (-m,-n,m,n),(-n,m,n,-m))
    coeff={}
    for path in paths:
        x=[0]*4
        for direction in path:
            axis=abs(direction)-1
            sign=1 if direction>0 else -1
            if sign<0:
                x[axis]-=1
            key=(tuple(x),axis)
            coeff[key]=coeff.get(key,0)+s.Rational(sign,4)
            if sign>0:
                x[axis]+=1
        assert x==[0]*4
    raw.append(coeff)

roots=(s.Integer(1),(-1+s.I*s.sqrt(3))/2,
       (-1-s.I*s.sqrt(3))/2)
periodic_ordered={}
for q in product(range(3),repeat=4):
    result=s.zeros(4)
    for (mu,nu),coeff in zip(planes,raw):
        for (x,axis),weight in coeff.items():
            phase=roots[(-sum(q[j]*x[j] for j in range(4)))%3]
            endpoint=1+roots[-q[axis]%3]
            result+=weight*phase*endpoint*gamma[axis]*gamma[mu]*gamma[nu]/16
    periodic_ordered[q]=result.applyfunc(s.expand)

count=0
for n in product(range(3),repeat=4):
    qplus=((n[0]+1)%3,)+n[1:]
    # The ordered Majorana bilinear retains the exact average of
    # the two periodic momenta obtained from each thermal momentum.
    direct=((periodic_ordered[n]+periodic_ordered[qplus])/2).applyfunc(s.expand)
    p=(s.pi*(2*n[0]+1)/3,)+tuple(
        2*s.pi*n[j]/3 for j in range(1,4))
    exact=gamma[0]*s.sin(p[0])*s.Rational(1,2)*sum(
        s.cos(p[j]/2)**2 for j in range(1,4))
    for i in range(1,4):
        exact+=gamma[i]*s.sin(p[i])*(
            sum(s.cos(p[j]/2)**2 for j in range(1,4) if j!=i)
            +(1+s.cos(p[0])*s.Rational(1,2))/2)
    exact=(s.I*exact/8).applyfunc(s.expand)
    assert direct==exact,(n,direct-exact)
    # The original three color coordinates all remain at the flat background.
    assert s.kronecker_product(s.eye(3),direct-exact)==s.zeros(12)
    count+=1
assert count==81
print("PASS: raw four-clover paths; all 81 thermal momenta; "
      "all 972 spin-color coordinates; exact Q(i,sqrt(3)) arithmetic.")

