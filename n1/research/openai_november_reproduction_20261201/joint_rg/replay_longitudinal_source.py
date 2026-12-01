"""Literal ratio-three, spatial-zero, AP temporal Gaussian Ward dictionary."""
import sympy as s

def vzero(n): return s.zeros(n)
def check_z(x): return all(s.expand(z)==0 for z in x)
L=3;c=s.Rational(1,3)
rows=0
for n in (4,6,8):
    N=3*n
    # Positive translation with a single AP seam.
    S=s.zeros(N)
    for j in range(N-1): S[j,j+1]=1
    S[-1,0]=-1
    Sc=s.zeros(n)
    for j in range(n-1):Sc[j,j+1]=1
    Sc[-1,0]=-1
    # Exact spin/color spatial block: Q=1/sqrt(3) on the temporal sites,
    # B=L^-1/2 Q=1/3. Centered cells use offsets -1,0,1 and AP winding.
    B=s.zeros(n,N)
    for a in range(n):
        for j in (-1,0,1):
            z=L*a+j
            B[a,z%N]=(-1 if z<0 else 1)*s.Rational(1,3)
    X=s.I*s.diag(*[(-1)**j for j in range(n)])
    Y=s.diag(*[X[j//3,j//3] if j%3==0 else 0 for j in range(N)])
    for spin in (1,-1):
      for charge in (1,-1):
        XF=charge*X;YF=charge*Y
        D=s.eye(N)-(S if spin==1 else S.T)
        G=(D+B.T*B/c).inv()
        A=s.eye(n)/c-B*G*B.T/c**2
        C=A.inv()
        E=G*B.T/c;F=B*G/c
        assert A==s.eye(n)-(Sc if spin==1 else Sc.T)
        assert G+E*C*F==D.inv()
        A1=XF*A-A*XF
        A2=(XF*A1-A1*XF)/2
        C1=-C*A1*C
        C2=-C*A2*C+C*A1*C*A1*C
        # Check against direct second-order expansion of the actual contact
        # B(t)=exp(tX) B exp(-tY) and fine Dirac D(t).
        B1=XF*B-B*YF
        B2=(XF*B1-B1*YF)/2
        D1=YF*D-D*YF;D2=(YF*D1-D1*YF)/2
        Bt1=YF*B.T-B.T*XF;Bt2=(YF*Bt1-Bt1*XF)/2
        M1=D1+(Bt1*B+B.T*B1)/c
        M2=D2+(Bt2*B+Bt1*B1+B.T*B2)/c
        G1=-G*M1*G;G2=-G*M2*G+G*M1*G*M1*G
        assert check_z(-A2-(B2*G*B.T+B1*G1*B.T+B1*G*Bt1+B*G2*B.T+B*G1*Bt1+B*G*Bt2)/c**2)
        # Pull fine end colors back and compare coefficient from literal legs.
        E1=(G1*B.T+G*Bt1)/c-YF*E
        F1=(B1*G+B*G1)/c+F*YF
        E2=(G2*B.T+G1*Bt1+G*Bt2)/c-YF*((G1*B.T+G*Bt1)/c)+YF**2*E/2
        F2=(B2*G+B1*G1+B*G2)/c+((B1*G+B*G1)/c)*YF+F*YF**2/2
        assert check_z(E2*C*F+E1*C1*F+E1*C*F1+E*C2*F+E*C1*F1+E*C*F2)
        direct=G2-YF*G1+G1*YF+YF**2*G/2-YF*G*YF+G*YF**2/2
        assert check_z(direct)
        assert not check_z(E*C2*F), 'frozen physical mixed maps do not cancel'
        assert not check_z(E*(-C*A2*C)*F), 'quadratic mass alone does not cancel'
        rows+=1
print(rows, 'exact AP spin/charge source-transport rows and two truncation witnesses per row')
