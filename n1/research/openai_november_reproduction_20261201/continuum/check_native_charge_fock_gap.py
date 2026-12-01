"""Exact two-state relative-mixing versus charge suppression check."""
from fractions import Fraction as Q

def mm(a,b):
    return [[sum(a[i][k]*b[k][j] for k in (0,1)) for j in (0,1)] for i in (0,1)]
def tr(a):return a[0][0]+a[1][1]
def t(a):return list(map(list,zip(*a)))
checks=0
for a in (Q(1,4), Q(1,2), Q(3,4), Q(7,8)):
    for k in range(1,12):
        s=Q(1,2**k); eta=s*s
        x=[[Q(1),a*s],[a*s,eta]]
        inv=[[eta,-a*s],[-a*s,Q(1)]]
        inv=[[v/(eta*(1-a*a)) for v in row] for row in inv]
        c=[[Q(0),-a*s],[a*s,Q(0)]]
        cti=mm(t(c),mm(inv,c))
        assert cti==[[v*a*a/(1-a*a) for v in row] for row in x]
        checks+=1
        xn=x
        for n in range(2,13):
            xn=mm(xn,x)
            assert 0<xn[1][1]/tr(xn)<=2*eta
            checks+=1
print(f"{checks} exact Fock relative mixing and charge-contact checks passed")
