#!/usr/bin/env python3
"""Independent exact finite checks of the author's weighted comparison lemma."""
from fractions import Fraction as F
from itertools import combinations
import json

def mat(rows):
    return [[F(x) for x in row] for row in rows]

def mul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]

def adj(A):
    return [list(row) for row in zip(*A)]

def add(A, B):
    return [[x+y for x,y in zip(ar,br)] for ar,br in zip(A,B)]

def scale(A, z):
    return [[F(z)*x for x in ar] for ar in A]

def tr(A):
    return sum(A[i][i] for i in range(len(A)))

def det(A):
    A=[list(row) for row in A]
    ans=F(1)
    for i in range(len(A)):
        j=next((j for j in range(i,len(A)) if A[j][i]),None)
        if j is None:
            return F(0)
        if i!=j:
            A[i],A[j]=A[j],A[i]
            ans=-ans
        pivot=A[i][i]
        ans*=pivot
        for j in range(i+1,len(A)):
            factor=A[j][i]/pivot
            for k in range(i+1,len(A)):
                A[j][k]-=factor*A[i][k]
    return ans

def psd(A):
    assert A==adj(A)
    for k in range(1,len(A)+1):
        for ix in combinations(range(len(A)),k):
            assert det([[A[i][j] for j in ix] for i in ix])>=0

def norm2(X,A,D):
    return tr(mul(mul(mul(adj(X),A),X),D))

A=mat([[1,0],[0,4]])
D=mat([[1,0],[0,9]])
V=[mat([[F(1,2),0],[0,F(1,2)]]),mat([[0,1],[F(-1,4),0]])]
W=[mat([[F(1,2),0],[0,F(1,2)]]),mat([[0,F(1,6)],[F(-3,2),0]])]
alpha=beta=F(1,2)
block=[[F(0) for _ in range(4)] for _ in range(4)]
for i in range(2):
    for j in range(2):
        term=mul(mul(adj(V[i]),A),V[j])
        for a in range(2):
            for b in range(2):
                block[2*i+a][2*j+b]=(alpha*A[a][b] if i==j else 0)-term[a][b]
psd(block)
right=add(mul(mul(W[0],D),adj(W[0])),mul(mul(W[1],D),adj(W[1])))
assert right==scale(D,beta)
records=[]
for X in [mat([[1,2],[3,-1]]),mat([[0,1],[0,0]]),mat([[1,0],[0,0]])]:
    output=add(mul(mul(V[0],X),W[0]),mul(mul(V[1],X),W[1]))
    before=norm2(X,A,D)
    after=norm2(output,A,D)
    assert after<=alpha*beta*before
    records.append({"input_norm2":str(before),"output_norm2":str(after),
                    "bound_norm2":str(alpha*beta*before)})
# Orientation check: W^* D W is not the required right-input condition.
D2=mat([[1,0],[0,F(1,4)]])
Wbad=mat([[0,0],[2,0]])
psd(add(D2,scale(mul(mul(adj(Wbad),D2),Wbad),-1)))
X=mat([[0,1],[0,0]])
before=norm2(X,mat([[1,0],[0,1]]),D2)
after=norm2(mul(X,Wbad),mat([[1,0],[0,1]]),D2)
assert after/before==16
print(json.dumps({
  "reviewer":"/root/scope_review",
  "claim":"finite review of weighted block proof; not a Wilson calculation",
  "positive_cases":records,
  "wrong_right_orientation_amplification":str(after/before),
  "status":"PASS"
},indent=2))
