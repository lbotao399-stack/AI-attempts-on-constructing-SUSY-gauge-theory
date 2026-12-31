#!/usr/bin/env python3
"""Exact finite frame identities for the original overlap current and Paper.Target.
No lattice expectation, renormalized source transport, or limit is tested.
Inputs: original checker blob 4377c8aba6b0bf5f65904aa55f74778d73c84b96;
old Energy e5ce1550, Charge limits 1674cc, Rotations 85f13a2;
Paper.Step02, Paper.Symmetry and Paper.Target (time index 3).
Run: python3 -I -B check_target_frame.py (requires SymPy).
"""
from itertools import combinations
import sympy as s

I = s.I
id2, id4 = s.eye(2), s.eye(4)
zero = s.zeros(2)
pauli = [s.Matrix([[0,1],[1,0]]), s.Matrix([[0,-I],[I,0]]), s.diag(1,-1)]
eps2 = s.Matrix([[0,1],[-1,0]])
blocks = lambda a,b,c,d: a.row_join(b).col_join(c.row_join(d))
# Original checker uses kron(sigma2, sigma_i), kron(sigma1, I2).
gold = [s.kronecker_product(pauli[1], p) for p in pauli] + [s.kronecker_product(pauli[0], id2)]
# Literal exact Paper.Step02 gamma matrices, independently entered.
g = [s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
     s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
     s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
     s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
assert g == gold
C = s.diag(eps2,-eps2) # literal Paper.Symmetry chargeConj
# Literal OLD measure_and_chiral.md blob1fd51842 §1: C_old = -spinJ Γ.
spinJ=s.diag(eps2,eps2)
C_old=-spinJ*s.diag(1,1,-1,-1)
assert C_old == -C
S = C*g[3]
S_old=C_old*g[3]
g5 = g[0]*g[1]*g[2]*g[3]
assert g5 == s.diag(1,1,-1,-1)
assert S.T == S and S.conjugate() == S
assert all(ga.T == -C*ga*C.inv() for ga in g)
R = I*g5*g[3]  # microscopic time-reflection variable map
E = [1,1,1,-1]
assert R == blocks(zero,I*id2,-I*id2,zero)
assert R**2 == id4 and R.H == R and R.det()==1
assert R.T*C*R == C
assert R*g5*R == -g5
assert all(R*g[mu]*R == E[mu]*g[mu] for mu in range(4))
# R is target SELF reflection. Cross old->target uses T=iR for the actual old C sign.
T_cross=I*R
assert T_cross.conjugate()==T_cross and T_cross.H*T_cross==id4
assert T_cross.det()==1 and T_cross.T*C*T_cross==C_old
assert all(T_cross*g[mu]*T_cross.inv()==E[mu]*g[mu] for mu in range(4))
# Old physical Majorana star +S_old; target physical star -(C gamma3)^T.
assert T_cross.conjugate()*S_old*T_cross.inv() == -S.T
# Chiral scalars swap without an extra sign after cross-frame C phase.
for sign in (1,-1):
    P=(id4+sign*g5)/2
    Popp=(id4-sign*g5)/2
    assert T_cross.T*C*P*T_cross == C_old*Popp
# Old t^nu and S_{+-} as in Forward Cone Eq22; spatial sigma are exactly standard.
t=[ga*C_old.inv() for ga in g]
assert t[3][:2,2:]*S_old[:2,2:].T == id2
assert [I*t[k][:2,2:]*S_old[:2,2:].T for k in range(3)] == pauli
assert S_old[:2,2:] == -eps2
# barQ = -eps Q* from old Q* = +eps barQ; target Q = -sqrt2 barQ_ph.
assert (-eps2)*eps2 == id2
assert T_cross[:2,2:]==-id2
for p in pauli:
    assert eps2*p.T*eps2.H == -p
H,*p = s.symbols('H p1 p2 p3', real=True)
old_alg = H*id2 + sum((p[k]*pauli[k] for k in range(3)), zero)
qmap = s.sqrt(2)*eps2
assert s.simplify(qmap*old_alg.T*qmap.H - 2*(H*id2-sum((p[k]*pauli[k] for k in range(3)),zero))) == zero
# Euclidean vector time reversal and Wick factors. Target field R F with factor (-i)^n old.
# Check conjugation on F_{mu,nu} X with every time-index combination.
for mu,nu in combinations(range(4),2):
    n = int(mu==3)+int(nu==3)
    a = I**n * E[mu]*E[nu]
    assert a == (-I)**n
    old_star_e = E[mu]*E[nu]*S_old
    assert a.conjugate()*T_cross.conjugate()*old_star_e * (a*T_cross).inv() == -S.T
# Old conserved current basis gamma(F) gamma_mu and T_mu=F_mu,nu gamma_nu.
# Actual target z,y shared real line: z=u1/2-u2/4, y=u2/4.
u1,u2 = s.symbols('u1 u2', real=True)
z,y = u1/2-u2/4,u2/4
for a,b in combinations(range(4),2):
    gf=(g[a]*g[b]-g[b]*g[a])/2 # F_ab=1, F_ba=-1
    for mu in range(4):
        T = (g[b] if mu==a else s.zeros(4)) - (g[a] if mu==b else s.zeros(4))
        assert g[mu]*gf-gf*g[mu] == 2*T
        current_e = u1*gf*g[mu]+u2*T
        current_target_e=(z*(g[a]*g[b]-g[b]*g[a])*g[mu]
                          +y*g[mu]*(g[a]*g[b]-g[b]*g[a]))
        assert s.simplify(current_target_e-current_e)==s.zeros(4)
        # F_target,M_ab = i^n F_target,E_ab. gammaM = i gammaE spatial.
        gM = [I*ga for ga in g[:3]]+[g[3]]
        n = int(a==3)+int(b==3)
        curM = I**n*(z*(gM[a]*gM[b]-gM[b]*gM[a])*gM[mu]
                       +y*gM[mu]*(gM[a]*gM[b]-gM[b]*gM[a]))
        fac = -1 if mu==3 else -I
        assert s.simplify(curM-fac*current_e)==s.zeros(4)
        # literal old->target E: F gets E_a E_b and X gets R.
        assert s.simplify(E[a]*E[b]*current_e*T_cross - E[mu]*T_cross*current_e)==s.zeros(4)
        assert s.simplify(E[a]*E[b]*curM*T_cross - fac*E[mu]*T_cross*current_e)==s.zeros(4)
# Spinor row generators, plane (rho,sigma) with point flow x_sigma += theta*x_rho.
# d(R^-1) row derivative +gamma_rho gamma_sigma/2.
# Spatial rotations A = exp(-i theta epsilon_ijk sigma_k/2), target row upper A^-1.
for i,j in combinations(range(3),2):
    k=3-i-j
    sign=s.LeviCivita(i,j,k)
    old_row=g[i]*g[j]/2
    tgt_row=s.diag(I*sign*pauli[k]/2,I*sign*pauli[k]/2)
    assert T_cross*old_row*T_cross.inv()==tgt_row
# Boost continuation theta=-i beta in old plane (4,k), target hat x=tI-x.sigma:
# A=exp(+beta sigma_k/2), infinitesimal target U row = diag(-sigma/2,+sigma/2).
for k in range(3):
    old_row=-I*g[3]*g[k]/2
    target_row=s.diag(-pauli[k]/2,pauli[k]/2)
    assert T_cross*old_row*T_cross.inv()==target_row
    # Vector boost from target h(x) = x_t I - Σx_i σ_i.
    x=s.symbols('x0:4', real=True)
    hat=x[3]*id2-sum((x[j]*pauli[j] for j in range(3)),zero)
    gen=(pauli[k]*hat+hat*pauli[k])/2
    assert s.simplify(gen - (-x[k]*id2+x[3]*pauli[k]))==zero
# Target bilinear transformation spinor projection orientation (algebra source nonzero old barLambda separate).
# gamma(F) spinor trace Wick factor = -1, and F time reflection cancels R gamma(F) conjugation.
for a,b in combinations(range(4),2):
    projE=(g[a]*g[b]-g[b]*g[a])/2
    gm=[I*ga for ga in g[:3]]+[g[3]]
    n=int(a==3)+int(b==3)
    projM=I**n*(gm[a]*gm[b]-gm[b]*gm[a])/2
    assert projM==-projE
    assert E[a]*E[b]*projM*T_cross==-T_cross*projE
# Target Gaussian exp(+1/2 lambda^T M lambda) has field-order covariance -M^{-1}.
# Known fine contact is thus -C^{-1} and the bilinear contact is exactly 6 (3 colours).
for sign in (1,-1):
    P=(id4+sign*g5)/2
    CP=C*P
    assert CP.T==-CP
    contact=3*sum(CP[i,j]*(-C.inv())[i,j] for i in range(4) for j in range(4))
    assert contact==6
assert T_cross*(-C_old.inv())*T_cross.T == -C.inv()
# Two-dimensional elementary Gaussian sign check: coefficient of λ1λ2 in exp(m λ1λ2) is m.
m=s.symbols('m', nonzero=True)
M=s.Matrix([[0,m],[-m,0]])
assert (-M.inv())[0,1]==1/m
# Literal doubled-grid fineSite 2x+1, reflection about fine coordinate1.
# Test finite cycle seam transport; general identity is in accompanying note.
for N in range(2,33):
    c=N//2
    cp=(-c-1)%N
    eta=lambda x,d: -1 if x%N==d else 1
    gauge=[1]
    for k in range(N): gauge.append(gauge[-1]*eta(k,c)*eta(k,cp))
    assert gauge[N]==gauge[0]
    for x in range(N):
        assert (2*((-x)%N)+1)%(2*N)==(2-(2*x+1))%(2*N)
        assert eta((-x-1)%N,c)==eta(x,cp)
        assert gauge[x]*eta(x,cp)*gauge[(x+1)%N]==eta(x,c)
    # sign flips on 12 spin-colour variables per lattice site do not affect top Berezin coefficient.
    assert all(r**12==1 for r in gauge)
# Noncommuting link-word check for mixed plaquette reflection. Letters:
# a=U_i(b), b=U_t(b+i-t), c=U_i(b-t), d=U_t(b-t).
a,b,c,d=s.symbols('a b c d',commutative=False)
P=c*b*a**-1*d**-1
reflected=a*b**-1*c**-1*d
assert s.expand(reflected-d**-1*P**-1*d)==0
print('PASS exact frame: 4 gamma, C/Pf, R reflection, star, 2 bilinears, Pauli, lower momentum algebra, 6x4 current rows, 6 spin generators, 6 gamma(F) projections')
