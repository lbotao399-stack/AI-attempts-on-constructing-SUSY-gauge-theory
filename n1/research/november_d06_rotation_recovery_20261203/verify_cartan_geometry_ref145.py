"""Independent finite checks, NOT uniform measure estimates, continuum proof or operator-domain verification.
Run python3 -I -B SCRIPT [authentic directory of pinned original inputs]."""
from pathlib import Path
from hashlib import sha1
import sys
from fractions import Fraction as Fr
import sympy as s
M=s.Matrix
Z=s.zeros
I=s.eye(3)
rot=[M([[1,0,0],[0,0,-1],[0,1,0]]),M([[0,0,1],[0,1,0],[-1,0,0]]),M([[0,-1,0],[1,0,0],[0,0,1]])]
def sk(x):return M([[0,-x[2],x[1]],[x[2],0,-x[0]],[-x[1],x[0],0]])
# w=[x_0,y_0,z_0,...]; endpoints of frozen stored oriented links
edges=[(0,1),(0,1),(1,0),(1,0)]
S=6; L=12
def fundamental(R):
    F=Z(L,S)
    for e,(a,b) in enumerate(edges):
        F[3*e:3*e+3,3*a:3*a+3]+=R[e].T
        F[3*e:3*e+3,3*b:3*b+3]-=I
    return F
def dual_exterior(R,eta):
    # U^-1 dU left invariant, [E_i,E_j]=E_[i,j].
    actual=Z(L)
    for e,(a,b) in enumerate(edges):
        r=R[e].T*eta[3*a:3*a+3,:]; t=eta[3*b:3*b+3,:]
        block=Z(3)
        for i in range(3):
            for j in range(3):
                u,v=I[:,i],I[:,j]
                block[i,j]=(-u.cross(r)).dot(v)-(-v.cross(r)).dot(u)-(r-t).dot(u.cross(v))
        assert block==-sk(r+t) # sigma-sum, NOT the difference appearing in B*
        actual[3*e:3*e+3,3*e:3*e+3]=block
    return actual
def aformnorm(A):return s.trace(A.T*A)/2
fixtures=0
for k in range(6):
    R=[rot[0],rot[1],rot[2],rot[k%3]**(k+1)]
    F=fundamental(R); B=F.T
    assert (B*F).det()!=0
    Q=F*(B*F).inv()*B; P=s.eye(L)-Q
    assert Q.T==Q==Q**2 and P*F==Z(L,S)
    # Local gauge transforms: g_a U_e g_b^-1, transported left components transform at target b.
    g=[rot[1]**(k+1),rot[2]**(k+2)]
    Rg=[g[a]*r*g[b].T for r,(a,b) in zip(R,edges)]
    Ge=s.diag(*(g[b] for a,b in edges)); Gs=s.diag(*g)
    assert fundamental(Rg)*Gs==Ge*F
    for a in range(3):
        v=M([1+a,k-2,3-a,k+2,-1-a,2])
        U=dual_exterior(R,v)
        assert aformnorm(U)<=8*v.dot(v) # degree four, each link contributes <=2 sum of endpoint squares
        du=M(S,L,lambda i,j:(11*i+7*j+k*a)%9-4)
        # The exterior of sum u_j X_j^flat at this point: u values v and arbitrary du.
        E=U+du.T*F.T-F*du
        assert P*E*P==P*U*P
        # Volume-independent contraction frame, K = exterior count of vertical slots (complex via polarization).
        G=M(L,L,lambda i,j:(i*i+3*j+k+2*a)%13-6); G=G-G.T
        K=Q*G+G*Q
        assert P*K*P==Z(L)
        mix=P*G*Q+Q*G*P; vv=Q*G*Q
        assert K==mix+2*vv and aformnorm(K)<=2*(s.trace(G.T*K)/2)
        fixtures+=1
print("PASS",fixtures,"actual compact-link gauge-equivariance, Maurer-Cartan plus-incidence, both-horizontal projection, exterior vertical counting fixtures")
# Check optimized energy accounting exactly over rational scalar parameter grid.
c=0
for A in (16,25,64,100,144):
    for b in range(1,9):
        for x in range(8):
            for v in range(6):
                assert (x+b*v)**2 <= (1+Fr(b*b,A))*(x*x+A*v*v)
                c+=1
print("PASS",c,"optimal Cauchy/Young Rayleigh-budget rational fixtures")
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path("n1/research/november_d06_rotation_recovery_20261203")
pins={'gauss_ward143.md':'02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4','hodge141.md':'eea11f616385cf6e5717621754a39960232c3547','shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767','clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4','weighted_vertical_band144.md':'c7207a85f39d795c2b28670874f046c64ea46e1c','projector_derivative144.md':'c099ccfe9e32d06eb41ca86194e72380ab67cfb1','low_horizontal144.md':'3390c390214f11404eaee6e39cdd95004bf2d95b'}
for f,sha in pins.items():
    data=(base/f).read_bytes(); assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==sha,(f,sha)
print("PASS",len(pins),"authentic R145 input blob pins")
