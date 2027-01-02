import sympy as s
from fractions import Fraction as Q
from itertools import product
Jspin=s.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
Jcolor=s.Matrix([[0,0,1],[0,-1,0],[1,0,0]])
J=s.kronecker_product(Jspin,Jcolor)
checks=0
assert J.T==-J; checks+=1
assert J*J.T==s.eye(12); checks+=1
pairs=[(i,j,J[i,j]) for i in range(12) for j in range(i+1,12) if J[i,j]]
assert len(pairs)==6 and all(abs(a)==1 for _,_,a in pairs); checks+=1
# Direct signed tag transformation on representative exact symplectic actions.
for k in range(4):
    S=s.eye(4)
    S[k,k]=0
    # Three rational unit quaternion rotations on paired slots.
    for a,b in [(s.Rational(3,5),s.Rational(4,5)),(s.Rational(5,13),s.Rational(12,13)),(0,1)]:
        U=s.eye(4)
        i=2*(k//2); j=i+1
        U[i,i]=a; U[j,j]=a; U[i,j]=b; U[j,i]=-b
        W=s.kronecker_product(U,s.eye(3))
        assert W*J*W.T==J; checks+=1
        for r,btag,sign in product((False,True),(False,True),(-1,1)):
            coeff=J if btag else -J
            mat=sign*(W if btag else W.conjugate())
            if r:
                mat=s.I*mat if btag else -s.I*mat
            actual=mat*coeff*mat.T
            target=J if (btag^r) else -J
            assert actual==target; checks+=1
# Depth-independent approximate source contraction test, numbers illustrative.
for L in (512,1024,2048):
    a=Q(1,2); eps=Q(1,100); c=Q(24); CE=Q(2); CB=Q(3); CR=Q(5)
    row1=1/(a*L)+eps/a+c*CE/(a*L)
    row2=CB/c+CR/L
    assert max(row1,row2)<Q(1,4); checks+=1
print(f'{checks} exact checks PASS')
