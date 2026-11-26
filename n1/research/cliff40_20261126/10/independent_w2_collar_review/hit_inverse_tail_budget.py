"""Exact 2D multi-path sensitivity and true-support priced tail regression."""
from fractions import Fraction as F
from itertools import product

def cubic_tail(L,t):
    a=L+1
    return t**L*(a**3/(1-t)+3*a*a*t/(1-t)**2
                  +3*a*t*(1+t)/(1-t)**3+t*(1+4*t+t*t)/(1-t)**4)
def col0(A):
    N=len(A); R=[list(row)+[F(i==0)] for i,row in enumerate(A)]
    for k in range(N):
        R[k]=[x/R[k][k] for x in R[k]]
        for i in range(N):
            if i!=k:
                p=R[i][k]
                R[i]=[x-p*y for x,y in zip(R[i],R[k])]
    return [row[-1] for row in R]

V=list(product(range(3),repeat=2)); N=len(V)
edge=[(i,j,min(sum(x),sum(y))) for i,x in enumerate(V) for j,y in enumerate(V)
      if i<j and sum(abs(a-b) for a,b in zip(x,y))==1]
def matrix(L):
    A=[[F(8*(i==j)) for j in range(N)] for i in range(N)]
    for i,j,d in edge:
        if d<L: A[i][j]=A[j][i]=F(-1)
    return A
q=F(1,2); c=F(1,4); L=2
g=col0(matrix(99)); approx=col0(matrix(L))
assert all(abs(g[i])<=c*q**sum(x) for i,x in enumerate(V))
assert any(d==L for _,_,d in edge) and len(edge)==12
# Treat every full inverse derivative label as reading the full original 9 sites.
# e^a=2, B=0, C_i=9 for all labels; no relabeling to an atom at edge endpoints.
w=2**9
prices=[]
for i,j,d in edge:
    exact=2*g[i]*g[j]
    assert 0<exact<=2*c*c*q**(2*d+1)
    if d>=L:
        prices.append(w*exact)
price=sum(prices)
explicit=4*w*2*c*c*q*cubic_tail(L,q*q)
assert 0<price<explicit and g[0]>approx[0]
assert g[0]-approx[0]<explicit/w
# Small recurrence check for the exact infinite cubic-tail expression.
assert cubic_tail(L,q*q)-(L+1)**3*(q*q)**L==cubic_tail(L+1,q*q)
print("9-site 2D grid, 12 edges, tested q=.5 and all exact sensitivities")
print("d>=2 weighted exact derivative sum",price,"closed-form majorant",explicit)
print("positive frozen-vs-original inverse block error",g[0]-approx[0],"upper < ",explicit/w)
