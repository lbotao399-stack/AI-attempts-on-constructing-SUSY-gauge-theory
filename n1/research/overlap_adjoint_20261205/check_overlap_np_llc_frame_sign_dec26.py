"""Exact convention audit: native Clifford f versus LLC derivative f++."""
import sympy as s
from itertools import combinations
I=s.I; sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
E=s.eye(2);Z=s.zeros(2)
def b(A,B,C,D):return A.row_join(B).col_join(C.row_join(D))
G=[b(Z,-I*p,I*p,Z) for p in sig]+[b(Z,E,E,Z)]
eps=s.Matrix([[0,1],[-1,0]]);C=b(-eps,Z,Z,eps);Ci=C.inv();ed_lower=Ci[2:,2:];ed=ed_lower.inv()
t=[(g*Ci)[:2,2:] for g in G]
L=s.diag(1,-1);D=I*sig[0]
assert L*eps*L.T==-eps
assert D*ed_lower*D.T==ed_lower
assert D*ed*D.T==ed
u=[L*m*D.T for m in t]
# native xyz,t mapped to LLC time,x,y,negative z, orientation preserving.
R=s.Matrix([[0,0,0,1],[1,0,0,0],[0,1,0,0],[0,0,-1,0]])
assert R.det()==1
sigmaE=[sum((R[mu,k]*u[k] for k in range(4)),s.zeros(2)) for mu in range(4)]
assert sigmaE==[-I*E,*sig]
planes=list(combinations(range(4),2))
raw=[];der=[]
for mu,nu in planes:
    a=(G[mu]*G[nu]*Ci)[0,0]
    d=sum(ed[i,j]*u[mu][0,i]*u[nu][0,j] for i in range(2) for j in range(2))
    assert s.simplify(a-d)==0
    # independently transform plane coefficient to LLC coordinates then contract with sigmaE.
    dprime=sum((R[i,mu]*R[j,nu]-R[i,nu]*R[j,mu])*sum(ed[a,b]*sigmaE[i][0,a]*sigmaE[j][0,b] for a in range(2) for b in range(2)) for i,j in planes)
    assert s.simplify(dprime-d)==0
    raw.append(a);der.append(d)
print("native Clifford",raw,"LLC derivative frame",der)
# q_native,- V_native,+dot = -Σ t^μ_{+dot}(γμ X)_-, with qV=-γ X. 
# Field and dot-frame rotation at q'=Lq and V'=LVD^T.
# Test arbitrary spinor input and check q'_- V'_+ = -2 X'_dot.
Qold=s.Matrix(2,4,lambda dot,k: -sum(t[mu][0,dot]*G[mu][1,k] for mu in range(4)))
Xframe=b(L,Z,Z,D)
Qprime=-D*Qold*Xframe.inv()
assert Qold==s.Matrix([[0,0,2,0],[0,0,0,2]])
assert Qprime==s.Matrix([[0,0,-2,0],[0,0,0,-2]])
print("PASS q frame; native q_-→opposite q'_-; f Clifford equals derivative f with inverse upper epsilon.")
