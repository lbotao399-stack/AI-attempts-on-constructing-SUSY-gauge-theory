#!/usr/bin/env python3
"""Distinct review replay of the root-authored six-state frequency extension."""
from fractions import Fraction as F
import json

def mat(rows):
    return [[F(x) for x in row] for row in rows]

def mul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]

def adj(A):
    return [list(row) for row in zip(*A)]

def diag(values):
    return [[v if i==j else F(0) for j in range(len(values))]
            for i,v in enumerate(values)]

def trace(A):
    return sum(A[i][i] for i in range(len(A)))

def lin(A, B, a, b):
    return [[a*x+b*y for x,y in zip(ar,br)] for ar,br in zip(A,B)]

def mark(a,c):
    return mat([[0,1,0,0,0,0],[1,0,0,0,0,0],
                [0,0,0,0,a,c],[0,0,0,0,-c,a],
                [0,0,a,-c,0,0],[0,0,c,a,0,0]])

a,c=F(3,5),F(4,5)
J,JB=mark(a,c),mark(1,0)
I=diag([F(1)]*6)
parity=diag([1,-1,1,1,-1,-1])
assert mul(J,J)==I==mul(JB,JB)
assert mul(mul(parity,J),parity)==lin(J,J,-1,0)
coefficient_gram=mat([[1+a*a,1+a],[1+a,2]])
assert coefficient_gram[0][0]*coefficient_gram[1][1]-coefficient_gram[0][1]**2==(1-a)**2>0
records=[]
for x,t in [(F(1,2),12),(F(1,2),13),(F(1,2),24),(F(2592,2593),12)]:
    ev=[F(1),x,F(1),x*x,x,x**3]
    T=diag(ev)
    N=3*t
    Z=sum(v**N for v in ev)
    M,MB=mul(mul(T,J),T),mul(mul(T,JB),T)
    E=lin(M,MB,1,-1)
    factors={s:(diag([v**(s-2) for v in ev]),
                diag([v**(N-s-2) for v in ev])) for s in [t-1,t,t+1]}
    def H(X,Y,s):
        left,right=factors[s]
        return trace(mul(mul(mul(adj(X),left),Y),right))/(N**3*Z)
    def Q(X,Y):
        return (H(X,Y,t-1)-H(X,Y,t+1))/2
    for i in range(6):
        for j in range(6):
            if M[i][j] or MB[i][j]:
                ratio=max(ev[i],ev[j])/min(ev[i],ev[j])
                assert 1/x<=ratio<=1/x**3
    y=x**t
    s1=(1/x-x)/2
    s3=(1/x**3-x**3)/2
    q0=s1*(y-y*y)
    qn=q0+s1*(y**7-y**8)
    qf=s3*(y**3-y**6)+s1*(y**4-y**5)
    G,B,cross=Q(M,M),Q(MB,MB),Q(M,MB)
    R=Q(E,M)
    factor=N**3*Z
    assert factor*G==q0+a*a*qn+c*c*qf
    assert factor*B==q0+qn
    assert factor*cross==q0+a*qn
    assert factor*R==(a*a-a)*qn+c*c*qf
    assert factor**2*(G*B-cross*cross)==(1-a)**2*q0*qn+c*c*qf*(q0+qn)>0
    assert Q(E,MB)==Q(MB,E)==(a-1)*qn/factor
    h0=y+y*y
    hn=h0+y**7+y**8
    hf=y**3+y**6+y**4+y**5
    for lam,mu in [(1,0),(0,1),(1,-1),(5,-3),(1,1),(3,-5)]:
        K=lin(M,MB,F(lam),F(mu))
        low=(lam+mu)**2+(a*lam+mu)**2
        assert low>0
        assert factor*H(K,K,t)==(lam+mu)**2*h0+(a*lam+mu)**2*hn+(c*lam)**2*hf
        assert factor*Q(K,K)==(lam+mu)**2*q0+(a*lam+mu)**2*qn+(c*lam)**2*qf
    records.append({"x":str(x),"t":t,"rho_float":float(B/G),
                    "R_over_G_float":float(R/G),"strict_gram":True,
                    "six_real_combinations_checked":True})
# Exact finite sign instance at the frequency matching #239, without huge output.
x=F(2592,2593)
y=x**4096
assert y<F(1,4)
D=x**-2+1+x*x
r=y*y*(D*(1+y+y*y)+y)/(1+y**6)
assert r<F(3,8)
s1=(1/x-x)/2
assert s1==F(5185,13442112)
assert 2/(1+a*a)==F(25,17)
assert (a*a-a)/(1+a*a)==F(-3,17)
print(json.dumps({
 "reviewer":"/root/scope_review","status":"PASS",
 "method":"complete six-state matrix-product traces plus exact scalar sign check",
 "direct_trace_records":records,
 "matching_frequency":{"x":str(x),"sinh_u":str(s1)},
 "large_exact_sign":{"t":4096,"r_less_than_3_over_8":True,"R_negative":True},
 "limits_from_analytic_leading_coefficients":{"B_over_G":str(2/(1+a*a)),"R_over_G":str((a*a-a)/(1+a*a))},
 "physical_Wilson_claim":False
},indent=2))
