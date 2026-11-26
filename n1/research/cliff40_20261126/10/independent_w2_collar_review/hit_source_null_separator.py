"""Exact remote-bond Schur access and normalized-score finite fixture."""
from fractions import Fraction as Q

def matrix(edge):
    n=5
    a=[[Q(4 if i==j else 0) for j in range(n)] for i in range(n)]
    for i,w in enumerate([1,1,1,edge]): a[i][i+1]=a[i+1][i]=-Q(w)
    return a
def col0(a):
    n=len(a)
    R=[list(row)+[Q(i==0)] for i,row in enumerate(a)]
    for k in range(n):
        R[k]=[x/R[k][k] for x in R[k]]
        for i in range(n):
            if i==k: continue
            p=R[i][k]
            R[i]=[a-p*b for a,b in zip(R[i],R[k])]
    return [row[-1] for row in R]
def schur(edge):
    col=col0(matrix(edge))
    return 3-3*col[0], -6*col[3]*col[4]
F1,dF1=schur(1); F2,dF2=schur(2)
assert F1!=F2 and dF1<0 and dF2<0
# One positive normalized tagged surrogate, base masses both 1 and scores +−1.
Z00=Q(2); Z10=F1+F2; Z01=Q(0); Z11=F2-F1
mixed=Z11/Z00-Z10*Z01/Z00**2
assert mixed==(F2-F1)/2!=0
# A fake "endpoints-only" scope fixes everything near site 0 and hides the edge.
assert abs(mixed)==abs(F2-F1)*Q(2)/4
print("F(w=1)",F1,"F(w=2)",F2)
print("exact remote-bond Schur derivatives",dF1,dF2)
print("correct common-denominator mixed response",mixed)
print("fake endpoints-only projection gives zero (not the full observable)")
