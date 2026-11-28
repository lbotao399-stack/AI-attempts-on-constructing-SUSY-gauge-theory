from fractions import Fraction as F
import json

def checkcell(L):
    V=L**4
    # Root-frame deterministic algebra check; signed transport is norm preserving.
    g=[(j%5-2,(-1)**j*(j%7-3)) for j in range(V)]
    ss=sum(sum(x*x for x in row) for row in g)
    tot=[sum(row[d] for row in g) for d in range(2)]
    variance=F(ss)-F(sum(x*x for x in tot),V)
    direct=sum((F(row[d])-F(tot[d],V))**2 for row in g for d in range(2))
    pair=0; s=[0,0]; q=[0,0]
    for j,row in enumerate(g):
        for d,x in enumerate(row):
            pair+=j*x*x-2*x*s[d]+q[d]
            s[d]+=x; q[d]+=x*x
    assert variance==direct==F(pair,V)
    unit=F(1,V)
    assert unit+F(V-1,V)==1
    return dict(L=L,V=V,point_retained_sq=str(unit),point_residual_sq=str(1-unit),pair_sum=pair)

# Literal two-variable contact receiver, finite algebra only.
# M=[[R,B],[-B^T,A]], R_01=2, B=I, A_01=1.
# For x=e_2,y=e_3, A^-1_01=-1, lifted rows give -1; M^-1_23=-2.
M=[[0,2,1,0],[-2,0,0,1],[-1,0,0,1],[0,-1,-1,0]]
AI=[[0,-1],[1,0]]
S= [[0,1],[-1,0]]
SI=AI
L=[[1,0],[0,1],[0,-1],[1,0]]
X=[[sum(L[i][k]*SI[k][d]*L[j][d]for k in range(2)for d in range(2))
    +(AI[i-2][j-2]if i>=2 and j>=2 else 0)for j in range(4)]for i in range(4)]
assert all(sum(M[i][k]*X[k][j]for k in range(4))==int(i==j)for i in range(4)for j in range(4))
assert (AI[0][1],X[2][3]-AI[0][1],X[2][3])==(-1,-1,-2)
print(json.dumps(dict(status='EXACT_RESIDUE_CONTACT_ALGEBRA_NOT_PHYSICAL_SUPPLIER',
 cells=[checkcell(L)for L in (3,5,7,9)],contact_direct=-1,contact_transferred=-1,contact_total=-2)))
