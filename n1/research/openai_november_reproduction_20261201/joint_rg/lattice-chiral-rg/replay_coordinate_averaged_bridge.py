"""Replay independent flat aliases and a source-complete Schur gate."""
import sympy as s
from fractions import Fraction as F
from itertools import product
from math import comb

orders=0
for p in (1009, 1201, 2017):
  for L in (3,):
    z=next(k for k in range(2,p) if pow(k,L,p)==1)
    inv=lambda x: pow(int(x)%p,-1,p)
    for sign in (1,-1):
      # q=fine variable z=e^(iq/L)-1. For the principal mode D_W^-1
      # has Laurent pair (residue,constant)=(1,1) or (-1,0).
      residue=sign;constant=int(sign==1)
      for a in product(range(L),repeat=4):
        if not any(a): continue
        ep=[pow(z,j,p) for j in a]
        W=sum(1-(v+inv(v))*inv(2) for v in ep)%p
        iSin=[(v-inv(v))*inv(2)%p for v in ep]
        det=(W*W-sum(x*x for x in iSin))%p
        constant=(constant+(W-sign*iSin[0])*inv(det))%p
      # Leading inverse of Laurent series and normalize L^-3 wave.
      lead=L*inv(residue)%p
      quad=-L*constant*inv(residue)**2%p
      C=F(6133,910)
      target_quad=(-sign*L*inv(2)-L**2*C.numerator*inv(C.denominator))%p
      assert lead==sign*L%p and quad==target_quad
      orders+=1
assert sum(F(2*comb(4,j)*2**j,3*j+1) for j in range(1,5))/3+F(1,6)==F(6133,910)

# Real rational submatrices, with deliberately non-symmetric Dirac data;
# the left and right maps are therefore distinct. Charge matrices are added
# by the analytic bridge; this independently replays the Dirac Schur map.
checks=0
for k in (1,2,3,5):
    D=s.Matrix([[5,k,-1,0],[-1,6,2,-1],[2,0,7,1],[1,2,-1,8]])
    B=s.Matrix([[1,0,2,-1],[0,2,1,k]])/5
    c=s.eye(2)/3
    J=s.eye(4)/7 # simultaneous original physical source test matrix
    E=[0,1];R=[2,3]
    de=D.extract(E,E); X=D.extract(E,R); Y=D.extract(R,E)
    dr=D.extract(R,R);g=de.inv(); be=B[:,0:2];br=B[:,2:4]
    cbar=c+be*g*be.T
    Rb=br-be*g*X; Lb=br.T-Y*g*be.T
    Pt=dr-Y*g*X
    M=D+B.T*c.inv()*B
    Me=M.extract(E,E);Mr=M.extract(R,R)
    Mp=Mr-M.extract(R,E)*Me.inv()*M.extract(E,R)
    assert Mp==Pt+Lb*cbar.inv()*Rb
    assert Me.det()*c.det()==de.det()*cbar.det()
    # Source-complete matrix for physical linear source and independent
    # retained source noise; equality includes the cross contact.
    joint=J[:,0:2]*g*J[:,0:2].T
    P=J[:,2:4]-J[:,0:2]*g*X
    Pleft=J[:,2:4].T-Y*g*J[:,0:2].T
    rr=Pt.inv()
    cov = s.BlockMatrix([[joint+P*rr*Pleft, J[:,0:2]*g*be.T+P*rr*Lb],
            [be*g*J[:,0:2].T+Rb*rr*Pleft,cbar+Rb*rr*Lb]]).as_explicit()
    direct=s.BlockMatrix([[J*D.inv()*J.T,J*D.inv()*B.T],
                [B*D.inv()*J.T,c+B*D.inv()*B.T]]).as_explicit()
    assert cov==direct
    assert cov[:4,4:]!=P*rr*Lb
    checks+=1
print(orders,'exact flat finite-field Laurent rows;',checks,'rational joint-contact source rows')
