# Original three-current W cokernel: exact rank of the surviving lower cubic pair source
Frozen 2026-12-30 21:26 UTC. Scope: same fixed completed derivative-compatible Spin-covariant reference T, original Algebra blob 5d6e73239bb2937d3225e85794f27910c7446791 (9),(17),(21),(22), Orders blob 5abf7d1955d0baebcec3ca7903501f2fb9090f2a. This is a reduction of numerical source readings, not a computation of their values.

Use prior U12-actual-original-three-current-single-W-little-group-singleton-correction-cokernel-dec30.md at p0=pW=0, p1=e4=-p2. Its scalar M_col involves spectator J1 and barJ2 only in their transverse little-group spin 1/2 summands, with q0 tensor W projected to spin1. Its lower W-current merger intertwiners are:
same C_mu=q0(B1_mu)+q1(B0_mu)/2+c times the projected q1R derivative term;
opposite C_mu=q2(B0_mu)/2+c times the projected q2R derivative term.
B_i factors through spin1 into the neutral vector R and one normal-vector slot; B2=0 exactly. Hence every lower odd output in these two proper-sublist corrections factors through the vector-spinor q_i R (not an independently arbitrary V7/2 spinor). The same fixed-reference choices of representatives and derivative labels used to define C are retained, including actual q_i R lifts and their possible null-class representatives. Each is paired with one remaining conjugate current in a homogeneous degree-three scalar contact array.

At p=e4 the little group is SU(2)_diag. Write S for its spin-1/2 doublet and V=1⊕3 for the time plus transverse components of the vector. A vector-spinor V⊗S decomposes into S_long⊕S_trans⊕Sym³S; the transverse read L^±(J,p)=Σ p_ρσ^±_{μρ} J_μ is onto S_trans, and kills the spin3/2 component. Let I_long(s) be the vector-spinor with only J4=s, and I_trans(s) be the unique transverse spin1/2 inclusion, normalized as the adjoint/right inverse of L restricted to that summand. The direct-sum multiplicities follow simply from 1⊗1/2=3/2⊕1/2.

For each orientation, take the actual degree-three lower pair scalar coefficient P_+(qR+,barJ-;p) or P_-(qbarR-,J+;p), as read by the literal two-label scalar centering/normal-coordinate prescription at the specified momentum. Restrict only the spectator slot to its S_trans via I_trans. P is little-group invariant. The output Sym³S therefore pairs to zero; each of S_long and S_trans pairs with spectator S by one invariant epsilon (or its basis-transported version). Consequently each oriented P contributes just TWO scalar readings, defined by
G_{+,L/T}=P_+(I_{L/T}(e_0),I_trans(e_1);e4),
G_{-,L/T}=P_-(I_{L/T}(e_0),I_trans(e_1);-e4),
with normalization epsilon(e0,e1)=1 chosen consistently. Here I_{L/T} are insertions into the vector-and-charge-label tensor of q_iR, not separate physical fields. The value at any other polarization is restored by the epsilon pairing and the fixed C_mu intertwiners. The other lower two-current merger at p1+p2=0 vanishes in this cubic component, as established earlier. No lower J-current source involving W spin3/2 remains. Thus the two real lower proper-sublist contributions to the single scalar cokernel need at most four scalar complex coefficient readings (two orientations times longitudinal/transverse), b, and c, with a finite algebraic contraction in the already defined M_col. This rank reduction neither assumes the two orientations are independent nor deletes the longitudinal output of q_iR.

Potential further reduction needs extra source confirmation: if the lower coincidence prescription literally respects Algebra(17) trace relations, one can replace q_iR by its fixed current-minus-trace representative. In an extension whose homogeneous degree-three J+/barJ− contact array satisfies both ordinary Ward transversality identities, the current part has no longitudinal component and has only one scalar transverse spin1/2 pairing at p=e4. Its trace part is obtained by the same trace contraction of that pairing. Ordered odd exchange then relates the reversed pair at -p to the same original scalar, with its fixed graded sign. Under **both** hypotheses all four readings are therefore determined by one scalar coefficient of the mixed two-current kernel. Neither hypothesis follows from separated Algebra(17) alone: that is explicitly an equation of classes, and a fixed original T can carry separate contact values of null representatives. It is not permissible to impose that trace-compatible coincidence scheme or choose its scalar to vanish while describing the original fixed-reference result as measured. This identifies an exact test to perform on its actual lower arrays and explicit contact representatives.

Likewise none of these four numbers is determined by the separated WJ detector. The latter gives c directly from physical noncoincident two-point data, and the old conditional conformal source gives a leading nonzero c in its pinned old law. It does not determine b or the same-reference mixed lower cubic counterterms. No U1 score claim.

## Exact nonzero doubly transverse polynomial in that lower scalar line (21:27 UTC)
In actual gamma/C convention define slash p=Σ p_μ γ_μ and A_μ=p²γ_μ-p_μ slash p. Then
 P_{μν}(p) = [p²γ_μ slash p γ_ν - p²p_νγ_μ - p²p_μγ_ν + p_μp_ν slash p] C^{-1}.
This is the polynomial expansion of A_μ slash p A_ν C^{-1}/p²; the displayed polynomial is valid at p=0 without division. Both divergences vanish identically by Clifford relation pslash²=p². The only blocks are opposite chiralities. Exact actual gamma/C arithmetic checks P_{μν}(p)=P_{νμ}(p)^T, hence P_{μν}(p)=-P_{νμ}(-p)^T, the required graded momentum exchange. At p=e4 the transverse 6×6 plus/minus block has rank 2, i.e. it is exactly the unique spin1/2 pairing in the doubly transverse sector (the complementary spin3/2 is dimension four). This gives an explicit nonzero admissible *lower two-point* cubic polynomial ambiguity in the dimension-seven product: neither isolated lower current conservation, graded exchange nor separated reference physics alone determines its coefficient. One must actually read its coefficient with T, or prove a simultaneous higher-contact scheme change is permitted. No assertion that arbitrary addition preserves all higher Orders compatibility.

Exact symbolic checker and receipt:
```python
import sympy as s
from itertools import product
I=s.I
G=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
C=G[3]*G[1]; Ci=C.inv()
p=s.symbols('p1:5'); p2=sum(x*x for x in p); ps=sum((x*g for x,g in zip(p,G)),s.zeros(4))
P={(m,n):(p2*G[m]*ps*G[n]-p2*p[n]*G[m]-p2*p[m]*G[n]+p[m]*p[n]*ps)*Ci for m,n in product(range(4),repeat=2)}
zero=lambda M:M.applyfunc(s.expand)==s.zeros(*M.shape)
for n in range(4): assert zero(sum((p[m]*P[m,n] for m in range(4)),s.zeros(4)))
for m in range(4): assert zero(sum((p[n]*P[m,n] for n in range(4)),s.zeros(4)))
for m,n in product(range(4),repeat=2):
 assert zero(P[m,n]-P[n,m].T)
 assert zero(P[m,n][:2,:2]); assert zero(P[m,n][2:,2:])
print('PASS polynomial P cubic, doubly transverse, graded momentum exchange, mixed chirality only.')
pe=dict(zip(p,[0,0,0,1]))
K=s.BlockMatrix([[P[m,n].subs(pe)[:2,2:] for n in range(3)] for m in range(3)]).as_explicit()
assert K.rank()==2
print('PASS transverse 6x6 plus-minus block rank 2, exactly spin1/2 channel (spin3/2 kernel).')
---
PASS polynomial P cubic, doubly transverse, graded momentum exchange, mixed chirality only.
PASS transverse 6x6 plus-minus block rank 2, exactly spin1/2 channel (spin3/2 kernel).
86429b831adbdbf5735ee2da3ca2793ecda0d65ea7174d9ef7e0a9f46aa2d108  u10-recover/check_mixed_current_cubic851.py
003b7a434b27f7fc05818941573cb493bbeb4c02b2a917d8133b5022d383992b  u10-recover/mixed-current-cubic.log

```

## Further exact cancellation in the trace-compatible lower pair sector (21:30 UTC)
Assume the two precise additional hypotheses above: the coincident lower pair prescription literally respects the class representative trace equations (17), and its homogeneous cubic J+/barJ− kernel is doubly transverse. These hypotheses may be checked against T or supplied in a compatible finite extension, but have not been established for original fixed T. In that sector the scalar spin1/2 polynomial coefficient is arbitrary; surprisingly its induced contribution to the exceptional D_T is zero, regardless of b and c.

Write K_{a;bcd,μρ}=epsilon_ab U_{cd,μρ}+epsilon_ac U_{bd,μρ}+epsilon_ad U_{bc,μρ}, where U_{cd,μρ}=sym_{cd}(t_{μ,c dot b} epsilon^{dot b dot d} t_{ρ,d dot d}). Then K describes the unique spin1 map to the derivative R tensor, up to an overall sign common to B and A; write A_low=v K∂R and B=b K R, with c_tr=-4v in previous epsilon convention. The lower same contact becomes b K_{e;bcd,μρ} q_aRρ+(b/2+v)K_{a;bcd,μρ}q_eRρ; opposite becomes (b/2+v)K_{a;bcd,νρ}qbar_fRρ. The original ordered list is J1,barJ2,W, so moving subset J1,W to front crosses one odd label (minus) and barJ2,W crosses two (plus). Remaining odd pair is read at +p or -p, including transpose/exchange from the lower physical kernel, not an extra arbitrary sign.

Algebra(17) in this trace-compatible coincidence dictionary gives q_a R_{βdotβ}=(1/3)J_{βdotβ a}+(2/3)J_{a dotβ β}, since the antisymmetric part is r epsilon_{aβ}barLambda_dotβ, and the analogous qbar R is minus this with dotted swap. Inverting the actual t=γC^{-1} dictionary gives the explicit qR maps on the vector-current basis; apply these to the unique rank-2 transverse cubic polynomial P at p=e4 from the preceding section. The conjugate column and row spaces of P's 6×6 mixed block are the exact dual inclusions of the two relevant transverse spin1/2 representations. This avoids a representation-basis or epsilon-lowered-index mistake. It is essential to contract with these dual inclusions, not an unverified guessed gamma trace. Contract the active q,W indices with inverse epsilon, leaving the two symmetric W indices; the spin2 component is killed. The resulting 16×3 exact finite matrix has columns for q0(B1), same half-B+derivative, opposite half-B+derivative. The first column is zero; the other two are exact negatives, rank one. Explicit nonzero rows (c,d,g,h)=(0,0,1,1), (1,1,0,0) give (0,24,-24), and four mixed rows give (0,12,-12). Thus the lower pair's coefficient multiplies b·0+(b/2+v)·(X−X)=0. No possible value of the scalar coefficient P, or the physical v, changes the projection in this conditional compatible sector. The remaining actual D_T therefore probes the own cubic normal coefficient and any trace/null or nontransverse coincidence defects (and possibly coordinated primary corrections); it cannot be paid merely by changing that one compatible lower spin1/2 pair scalar. This conclusion does not identify the original fixed-reference arrays with the compatible extension.

Exact check uses the previous checker as a gamma/P source (filename check_mixed_current_cubic851.py, SHA 86429b831adbdbf5735ee2da3ca2793ecda0d65ea7174d9ef7e0a9f46aa2d108, content above). Execute from the workspace parent with both files under u10-recover. Script and raw output:
```python
exec(open('u10-recover/check_mixed_current_cubic851.py').read().split("for n in range(4)")[0])
from itertools import product
B=range(2)
E=Ci[:2,:2]; Ed=Ci[2:,2:]; Ei=E.inv(); Edi=Ed.inv()
t=[(G[mu]*Ci)[:2,2:] for mu in range(4)]
# inverse map from vector bispinor using direct inverse
tm=s.Matrix(4,4,lambda idx,mu:t[mu][idx//2,idx%2]); ti=tm.inv()
def U(c,d,mu,rho):
 # d_{c}^{dot d}R_{d dot d}, symmetrized in c,d
 return s.expand(sum((t[mu][c,db]*Edi[db,dd]*t[rho][d,dd]+t[mu][d,db]*Edi[db,dd]*t[rho][c,dd])/2 for db,dd in product(B,repeat=2)))
def K(a,b,c,d,mu,rho):
 return E[a,b]*U(c,d,mu,rho)+E[a,c]*U(b,d,mu,rho)+E[a,d]*U(b,c,mu,rho)
# qR maps on physical vector-current: plus 1/3 J+2/3 swap; minus negative swapped analogue.
def MP(rho,a,sig,e):
 return s.Rational(1,3)*int(rho==sig)*int(a==e)+s.Rational(2,3)*sum(ti[rho,2*b+db]*t[sig][a,db]*int(b==e) for b,db in product(B,repeat=2))
def MM(rho,a,sig,e):
 return -s.Rational(1,3)*int(rho==sig)*int(a==e)-s.Rational(2,3)*sum(ti[rho,2*b+db]*t[sig][b,a]*int(db==e) for b,db in product(B,repeat=2))
pe=dict(zip(p,[0,0,0,1])); Kp={(r,n):P[r,n].subs(pe)[:2,2:] for r,n in product(range(4),repeat=2)}
Km={(r,n):-P[r,n].subs(pe)[2:,:2] for r,n in product(range(4),repeat=2)}
Gp={(rho,a,nu,f):s.simplify(sum(MP(rho,a,sig,e)*Kp[sig,nu][e,f] for sig,e in product(range(4),B))) for rho,a,nu,f in product(range(4),B,range(3),B)}
Gm={(rho,f,mu,e):s.simplify(sum(MM(rho,f,sig,d)*Km[sig,mu][d,e] for sig,d in product(range(4),B))) for rho,f,mu,e in product(range(4),B,range(3),B)}
# spectator spin1/2 inclusions: use gamma commutator maps adjoint.
Kmat=s.BlockMatrix([[Kp[m,n] for n in range(3)] for m in range(3)]).as_explicit()
U0=s.Matrix.hstack(*Kmat.columnspace()).conjugate()
V0=s.Matrix.hstack(*Kmat.T.columnspace()).conjugate()
Ip=[U0[2*m:2*m+2,:] for m in range(3)]
Im=[V0[2*m:2*m+2,:] for m in range(3)]
# After active q0 W trace, scalar array on W symmetric spin1, spectator spinors spin1/2 each.
ou=[]
for c,d,g,h in product(B,repeat=4):
 # first q0(B1), second q1(B0)/2 + derivative term, third q2(B0)/2 + derivative term
 v=[0,0,0]
 for a,b,mu,nu,e,f,rho in product(B,B,range(3),range(3),B,B,range(4)):
  w=Ei[a,b]*Ip[mu][e,g]*Im[nu][f,h]
  if not w: continue
  v[0]+= -w*K(e,b,c,d,mu,rho)*Gp[rho,a,nu,f]
  v[1]+= -w*K(a,b,c,d,mu,rho)*Gp[rho,e,nu,f]
  v[2]+= +w*K(a,b,c,d,nu,rho)*Gm[rho,f,mu,e]
 v=[s.simplify(x) for x in v]
 ou.append(((c,d,g,h),v))
print('raw projected arrays',[(k,v) for k,v in ou if any(v)])
M=s.Matrix([v for k,v in ou])
print('rank',M.rank(), 'null space',M.nullspace())
assert M.rank()==1 and M[:,0]==s.zeros(M.rows,1) and M[:,1]+M[:,2]==s.zeros(M.rows,1)
print("PASS zero q0(B1) column and exact cancellation of equal half-B+derivative columns in the trace-compatible doubly transverse spin1/2 projection.")
---
raw projected arrays [((0, 0, 1, 1), [0, 24, -24]), ((0, 1, 0, 1), [0, 12, -12]), ((0, 1, 1, 0), [0, 12, -12]), ((1, 0, 0, 1), [0, 12, -12]), ((1, 0, 1, 0), [0, 12, -12]), ((1, 1, 0, 0), [0, 24, -24])]
rank 1 null space [Matrix([
[1],
[0],
[0]]), Matrix([
[0],
[1],
[1]])]
PASS zero q0(B1) column and exact cancellation of equal half-B+derivative columns in the trace-compatible doubly transverse spin1/2 projection.
a8051d9f8b0acfe84b69304e2e597ad706b6f46cf86d831b57f8e48d78254cc9  u10-recover/check_trace_compatible_three_current_recoupling851.py
9968c39e514fe731506d956b2565058ee0bc8284096890b728f511cc551f61ce  u10-recover/trace-compatible-recoup.log

```

## Actual trace compatibility and complete five-invariant lower-pair reduction (21:31 UTC)
Algebra Lemma 1 explicitly gives N∩V_{7/2}=0 for large L. Algebra Step 1 places qR, J and Lambda in this very V_{7/2}, and no lower odd derivative source exists. Thus the class trace relation (17) is equality in the actual original lowest-odd field coordinates, not merely separated equivalence. Contacts §1 is multilinear in those same independent columns and profile derivatives. No separate trace-compatible scheme hypothesis is needed for these lower outputs. B7 independent scientific ACCEPT confirmed this source and previous finite recoupling, including weighted half, actual derivative sign, graded subset signs, and rank2 dual inclusions. Double transversality remains a separate issue.

We can now drop double transversality as well, replacing it by one actual divergence-defect scalar. At p=e4 the plus/minus vector-spinor has 2 copies of spin1/2 and one spin3/2 in each orientation. Hence its ordered little-group invariant pair space has dimension 2²+1=5. In mixed upper-right chirality, a basis of this space as cubic momentum polynomials (suppress final C^{-1} and chirality block) is
 A: p²γ_mu pslash γ_nu;
 B: p² p_mu γ_nu;
 C_: p² p_nu γ_mu;
 D: p² δ_muν pslash;
 E: p_mu p_nu pslash.
The script checks exact rank five of their arrays at e4, so this is complete even by little-group covariance alone. Coefficients A,B,C_,D,E below denote the five scalar values of the actual fixed-reference cubic pair, not a joint arbitrary polynomial subtraction. The opposite orientation at -p is obtained by the exact graded exchange, namely minus transpose of the literal upper orientation P_{νμ}(p); it is not an independent value.

Use the same rank2 dual spin1/2 inclusions and active qW inverse epsilon projection and actual qR maps as above. The resulting three columns for q0(B1), same half-B+derivative and opposite half-B+derivative share one invariant tensor (normalize its row0011=1, other four mixed rows 1/2, row1100=1). Their coefficients are exactly
 A: (-8,-8,-24), B: (-8,-32,0), C_: (0,0,0), D: (0,-8,8), E: (0,0,0).
Combine coefficients b for col0, b/2+v for each of col1,col2. Then the entire projected proper-sublist lower cubic contribution is
  -(A+B)(24 b+32 v) times the invariant tensor.
In particular A+B is exactly the coefficient of the first current divergence p_mu P_{mu nu} on a transverse spectator index at p=e4 (there only μ=4 contributes; A and B yield the same γν and C_,D,E vanish). Thus no second current transversality or independent scalar pair matching is required. The two lower W-current mergers can contribute to the scalar cubic receiver only through that one **actual** lower plus-current homogeneous degree-four Ward contact defect. After a valid lower Ward completion cancelling it, the contributions vanish even for nonzero b and v and arbitrary remaining lower cubic normalization. If fixed original T does not cancel that degree-four divergence, its same-source actual defect value remains to be measured; this formula supplies its exact coefficient and does not infer zero from separated conservation. The exceptional own coefficient and any coordinated singleton corrections still require their actual source. No score/physical lift claim.

Exact general script depends on the prior recoupling checker and gamma/P checker (both archived above). File and raw receipt:
```python
exec(open('u10-recover/check_trace_compatible_three_current_recoupling851.py').read().split('pe=dict')[0])
from functools import lru_cache
K=lru_cache(None)(K); MP=lru_cache(None)(MP); MM=lru_cache(None)(MM)
Kref={(r,n):P[r,n].subs(dict(zip(p,[0,0,0,1])))[:2,2:] for r,n in product(range(4),repeat=2)}
Kmat=s.BlockMatrix([[Kref[m,n] for n in range(3)] for m in range(3)]).as_explicit()
U0=s.Matrix.hstack(*Kmat.columnspace()).conjugate(); V0=s.Matrix.hstack(*Kmat.T.columnspace()).conjugate()
Ip=[U0[2*m:2*m+2,:] for m in range(3)]; Im=[V0[2*m:2*m+2,:] for m in range(3)]
d=lambda i,j:int(i==j)
basis=[
 ('A gamma pslash gamma',lambda r,n:G[r]*G[3]*G[n]),
 ('B p_r gamma_n',lambda r,n:d(r,3)*G[n]),
 ('C p_n gamma_r',lambda r,n:d(n,3)*G[r]),
 ('D delta_rn pslash',lambda r,n:d(r,n)*G[3]),
 ('E p_r p_n pslash',lambda r,n:d(r,3)*d(n,3)*G[3])]
mat=[]
basis_arrays=[]
for name,fn in basis:
 Kp={(r,n):(fn(r,n)*Ci)[:2,2:] for r,n in product(range(4),repeat=2)}
 basis_arrays.append(s.Matrix([Kp[r,n][a,f] for r,n,a,f in product(range(4),range(4),B,B)]))
 Km={(r,n):-Kp[n,r].T for r,n in product(range(4),repeat=2)}
 Gp={(rho,a,nu,f):s.simplify(sum(MP(rho,a,sig,e)*Kp[sig,nu][e,f] for sig,e in product(range(4),B))) for rho,a,nu,f in product(range(4),B,range(3),B)}
 Gm={(rho,f,mu,e):s.simplify(sum(MM(rho,f,sig,d)*Km[sig,mu][d,e] for sig,d in product(range(4),B))) for rho,f,mu,e in product(range(4),B,range(3),B)}
 ou=[]
 for c,d0,g,h in product(B,repeat=4):
  v=[0,0,0]
  for a,b,mu,nu,e,f,rho in product(B,B,range(3),range(3),B,B,range(4)):
   w=Ei[a,b]*Ip[mu][e,g]*Im[nu][f,h]
   if not w: continue
   v[0]+=-w*K(e,b,c,d0,mu,rho)*Gp[rho,a,nu,f]
   v[1]+=-w*K(a,b,c,d0,mu,rho)*Gp[rho,e,nu,f]
   v[2]+=+w*K(a,b,c,d0,nu,rho)*Gm[rho,f,mu,e]
  ou.append(((c,d0,g,h),[s.simplify(x) for x in v]))
 M=s.Matrix([v for k,v in ou])
 print(name,'rank',M.rank(),'row0011',M[3,:], 'nonzero',[(k,v) for k,v in ou if any(v)])
 mat.append(M)
assert mat[0]-mat[1]-mat[2]+mat[4] != s.zeros(16,3)
Mtrans=mat[0]-mat[1]-mat[2]+mat[4]
assert Mtrans[:,0]==s.zeros(16,1) and Mtrans[:,1]+Mtrans[:,2]==s.zeros(16,1)
assert s.Matrix.hstack(*basis_arrays).rank()==5
assert mat[0][:,0] == mat[1][:,0]
assert mat[0][:,1]+mat[0][:,2] == mat[1][:,1]+mat[1][:,2]
for X in mat[2:]:
 assert X[:,0]==s.zeros(16,1) and X[:,1]+X[:,2]==s.zeros(16,1)
print('PASS 5 independent little-group invariant basis arrays, first-slot divergence alone controls all lower W merger contributions.')
---
A gamma pslash gamma rank 1 row0011 Matrix([[-8, -8, -24]]) nonzero [((0, 0, 1, 1), [-8, -8, -24]), ((0, 1, 0, 1), [-4, -4, -12]), ((0, 1, 1, 0), [-4, -4, -12]), ((1, 0, 0, 1), [-4, -4, -12]), ((1, 0, 1, 0), [-4, -4, -12]), ((1, 1, 0, 0), [-8, -8, -24])]
B p_r gamma_n rank 1 row0011 Matrix([[-8, -32, 0]]) nonzero [((0, 0, 1, 1), [-8, -32, 0]), ((0, 1, 0, 1), [-4, -16, 0]), ((0, 1, 1, 0), [-4, -16, 0]), ((1, 0, 0, 1), [-4, -16, 0]), ((1, 0, 1, 0), [-4, -16, 0]), ((1, 1, 0, 0), [-8, -32, 0])]
C p_n gamma_r rank 0 row0011 Matrix([[0, 0, 0]]) nonzero []
D delta_rn pslash rank 1 row0011 Matrix([[0, -8, 8]]) nonzero [((0, 0, 1, 1), [0, -8, 8]), ((0, 1, 0, 1), [0, -4, 4]), ((0, 1, 1, 0), [0, -4, 4]), ((1, 0, 0, 1), [0, -4, 4]), ((1, 0, 1, 0), [0, -4, 4]), ((1, 1, 0, 0), [0, -8, 8])]
E p_r p_n pslash rank 0 row0011 Matrix([[0, 0, 0]]) nonzero []
PASS 5 independent little-group invariant basis arrays, first-slot divergence alone controls all lower W merger contributions.
f0771c4ee736e815c4ef7d7ad97f99c9e6c4106d134b5afe8cc873f3db48c100  u10-recover/check_general_three_current_recoupling851.py
869982b8ae0d343c5b8afb6379ebdb6e6842283d62493ed7cbe14474b79aea40  u10-recover/general-recoup.log

```

## Direct actual lower Ward coefficient and fixed-reference versus compatible extension
B7 independently ACCEPTED the complete five-invariant calculation, including dimension 5, graded upper-to-lower exchange, the row0011 coefficient and first-slot divergence read. On the original fixed T a direct quantitative scalar test is available, without introducing any guessed general two-point counterterm. Set n_a to the centered plus divergence with test-derivative convention J_{mu a}(∂_mu f). For the two incident positions x,y, choose weighted center z=(x+y)/2 and u=x-y, with joint test Φ(x,y)=g(z) u_4^4 χ(u)/4! where ∫g=1 and χ is compact smooth and identically one near zero. Orders (1) d_x=(∂x−∂y)/2 sends u to 1; ∂u_4^4 isolates the indicated quartic normal jet. Take a transverse ν=i in barJ_{i dot f} and fixed a,dot f with (γ_i C^{-1})_{a dot f} nonzero. Contacts (1),(2) since output bound is 9/2+7/2−4=4, and Contacts §2 detecting tests, imply that ω(T(n_a barJ_{i dot f})(Φ)) is exactly the normal-degree-four scalar contact (all lower jet coefficients and field outputs vanish on this test, and any common tangential derivative integrates to zero). This is an ordinary W=1 read under the same physical denominator. Divide by (γ_i C^{-1})_{a dot f} in the consistent test polynomial convention to calibrate its scalar leading divergence along the fourth axis. Algebra(23a) confirms the separated pair divergence is local; its degree-zero vacuum energy m is absent in this quartic test and cannot be confused with it. No new mass-gap or vacuum-energy assumption is used.

Crucial distinction: a full two-current extension is a distribution, not a canonical polynomial. Its decomposition into a separated-kernel extension plus a local cubic scalar polynomial is only meaningful once the reference subtraction has been fixed. The exact algebraic result -(A+B)(24b+32v) concerns the actual local cubic array under comparison. If G^T and G^star are two extensions agreeing away the diagonal and at lower field normalizations, their difference at dimension-seven product is a local polynomial of degree at most three in the fixed normal coordinates. If G^star additionally has vanishing homogeneous degree-four plus divergence on the transverse spectator, the coefficient α=A+B of that difference is exactly the direct fixed-reference quartic Ward read above (up to the declared test derivative sign). Hence the exact relative contribution of this lower scalar *difference*, through the same given lower W-current merger maps, is -(24b+32v)α times the invariant. This comparison uses the prior compatible two-current extension proof; it is not an identification of an arbitrary chosen decomposition's cubic polynomial with the full T Ward defect. If the fixed-reference scalar ledger isolates its local polynomial against a base extension already satisfying this Ward condition, the direct read measures its A+B itself. For any different base extension its degree-four contact must be subtracted explicitly. This is why full T conservation alone does not determine an arbitrary separated-extension subtraction. Changes to other higher maps in a simultaneous complete scheme remain separate. Actual quartic T value has not been evaluated numerically.

Strict native replay note: original packet120 source OriginalActualOuterMultiCurrent851.lean SHA 109f1d90a3114e4f9ae7c6ef939684f9d23b1eb8efea7f1de59954f076d725b6 replayed using Lean4.32.0 commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, --trust=0 -j1 -DwarningAsError=true. Interrupted after over 5 minutes due shared CPU/I/O (exit 130, empty raw stdout). This is neither strict pass nor failure; earlier attributed default PASS4 remains only prior evidence. No heavy compiler currently running.
