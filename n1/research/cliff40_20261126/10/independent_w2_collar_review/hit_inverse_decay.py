"""Exact finite-chain check of read radius and inverse sensitivity inequalities."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
ns=run_path(str(Path(__file__).with_name("hit_source_null_separator.py")))
s=Q(4)
pairs=[(1,Q(1,2)),(2,Q(3,4))]
def coefficient(w,n):
    A=ns["matrix"](w)
    R=[[Q(i==j)-A[i][j]/s for j in range(5)] for i in range(5)]
    v=[Q(i==0) for i in range(5)]
    terms=[]
    for _ in range(n+1):
        terms.append(v[0])
        v=[sum(a*b for a,b in zip(row,v)) for row in R]
    return terms
a,b=[coefficient(w,12) for w,_ in pairs]
assert a[:8]==b[:8] and b[8]-a[8]==Q(3,4**8)
for (w,q),partial in zip(pairs,[a,b]):
    exact=ns["col0"](ns["matrix"](w))
    c=Q(1,4)/(1-q)
    assert all(abs(exact[i])<=c*q**i for i in range(5))
    dF=ns["schur"](w)[1]
    bound=6*c*c*q**7
    assert abs(dF)<bound
    finite=sum(partial)/s
    assert abs(exact[0]-finite)<=c*q**13
    print("chain w",w,"q",q,"exact |dSchur/dw|",abs(dF),"legal analytic bound",bound)
print("endpoint finite expansion: exact read prefix agrees through j=7, remote bond first affects j=8 by",b[8]-a[8])
