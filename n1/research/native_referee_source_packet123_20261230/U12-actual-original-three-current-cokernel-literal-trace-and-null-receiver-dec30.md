# Literal trace reduction of the exceptional original three-current scalar contact
Frozen 2026-12-30 21:35 UTC. Same fixed original selected T, derivative-compatible and Spin-covariant completion, large-L Algebra Lemma1 (N∩V_{7/2}=0). No score or actual scalar value. Inputs prior U12-actual-original-three-current-single-W-little-group-singleton-correction-cokernel-dec30.md and U12-actual-original-three-current-collinear-lower-cubic-pair-rank-reduction-dec30.md. B7 independently accepted latter's five-invariant and direct quartic lower defect read, including normal sign.

At p0=pW=0, p1=e4=-p2, the independent exceptional scalar receiver projects both spectator current slots to their transverse spin1/2 representations, and the active q0,W to the spin1 low component. Prior exact mixed cubic P gave rank2 plus/minus block. Its conjugate column/row spaces supply precise dual inclusions Iplus,Iminus. The actual Algebra(3) t^μ=γ_μ C^{-1}, epsilon blocks of C^{-1}, provide literal full trace reads
 T_+(J)_{dotβ}=Σ_{a,b,μ} epsilon^{ab} t^μ_{b dotβ} J_{μa}=-2r barΛ_dotβ,
 T_-(barJ)_β=Σ_{dot a,dot b,μ} epsilon^{dot a dot b}t^μ_{β dot b}barJ_{μ dot a}=-2bar r Λ_β.
These are literal coordinate equalities on V_{7/2}, not a separated quotient ambiguity: Algebra Lemma1 says the null subspace there is zero (large L), and all labels lie at that weight without derivative additions.

Actual gamma matrix arithmetic checks that the spatial restrictions of these two coefficient matrices have rank2 and exactly span Iplus,Iminus, with both basis conversions diag(-i,+i). The fourth-vector coefficients in both full trace matrices are -I. Therefore the actual transverse trace reads in corresponding spinor bases are full trace plus J_4, i.e.
 T_+^perp = -2r barΛ + J_4,  T_-^perp = -2bar r Λ + barJ_4.
On the collinear normal scalar momentum read, test-derivative divergences n_i=J_i(∂·) have n1=p1·J1=J_{1,4} and n2=p2·barJ2=-barJ_{2,4}. These are coefficient identities at p1=e4,p2=-e4, not claims that a divergence operator equals a dimension-7/2 current as a physical field.

Let C_{0,3} denote the homogeneous own scalar normal coefficient of C(n0;J1,barJ2,W), with active qW low contraction and both spectator reads made using T_+^perp,T_-^perp. The conversion diag(-i,+i) accounts for the previous I basis; the remaining unique scalar little-group contraction is nonzero and fixed. With all label order retained, multilinearity gives the following exact receiver for the projected array:
 C_{0,3} = 4r bar r C(n0;barΛ,Λ,W)_{3}
           +2r C(n0;barΛ,n2,W)_{4}
           -2bar r C(n0;n1,Λ,W)_{4}
           -C(n0;n1,n2,W)_{5}.
Each right side is read at the same p configuration and active qW/remaining spinor contraction, with homogeneous normal degree indicated (each extra divergence increases output bound and derivative degree by one). This is a statement on actual fixed-reference coefficients, not a formal identification of distributions of different weights. Contacts §1 explicitly uses original profile derivatives before restrictions. Differentiating its complete identity on spectator profiles, re-expressing normal/tangential derivatives via Orders (1),(2), and invoking the same coefficient uniqueness supplies the derivative rule on the own numerical component. Tangential derivatives integrate to zero there. Thus replacing J_4 by n at the collinear read uses precisely multiplication by its normal momentum component; no hidden derivative of the local operator dictionary remains in the numerical top coefficient. Signs are test-derivative signs (minus ordinary distributional divergence), and no odd reorder is made in the displayed trace expansion.

The terms with a second null can be reduced by literal Orders(5) with two odd centered nulls, e.g. C(n0;n1,Λ,W)+C(n1;n0,Λ,W)=H01+H10, and likewise for n2. On the own top numerical scalar C(n1;n0,...), the derivative on the original n0 slot supplies p0=0, so that term vanishes on this collinear read. The H sums involve actual smaller sublist contacts and their multiplicities, no new arbitrary top four-position coefficient. For the single triple-null term use the derivative rule for n2 on C(n0;n1,barJ2,W), then the same two-null identity with remaining list {barJ2,W} in U; V_{7/2} has no null, so these are allowed U representatives. Again p0=0 kills the reverse L term. The derivative rule multiplies the H receiver on the barJ2 slot by p2, with its graded ordering and full normal-coordinate factors retained. This avoids assuming Orders(5) itself applies directly when a remaining spectator is null.

Consequently the own exceptional scalar of the three-current W problem is expressible through one lower-spinor-only top contact, C(n0;barΛ,Λ,W) projected onto its collinear spin scalar, and actual smaller sublist H compositions (still require their numerical values), rather than independent current transverse-spinor arrays. The latter lower H include previously reduced b,v and current-pair quartic defect. The remaining barΛ,Λ top contact is not known zero by separated conservation or q^2=0; Lambda and barLambda are q of the chiral scalars in Algebra (16) and may supply a further smaller action/contact comparison. This is a definite same-source target and does not assert independent control of the trace-only top scalar without simultaneously preserving the physical current contact dictionary.

Exact gamma/C checker depends on the preceding recoupling and cubic checkers at names under u10-recover. Script and raw receipt:
```python
exec(open('u10-recover/check_trace_compatible_three_current_recoupling851.py').read().split('pe=dict')[0])
pe=dict(zip(p,[0,0,0,1])); Kp={(r,n):P[r,n].subs(pe)[:2,2:] for r,n in product(range(4),repeat=2)}
Kmat=s.BlockMatrix([[Kp[m,n] for n in range(3)] for m in range(3)]).as_explicit()
Iplus=s.Matrix.hstack(*Kmat.columnspace()).conjugate(); Iminus=s.Matrix.hstack(*Kmat.T.columnspace()).conjugate()
Tplus=s.Matrix(8,2,lambda i,o:sum(Ei[i%2,b]*t[i//2][b,o] for b in B))
Tminus=s.Matrix(8,2,lambda i,o:sum(Edi[i%2,db]*t[i//2][o,db] for db in B))
for I0,T0 in [(Iplus,Tplus),(Iminus,Tminus)]:
 assert T0[:6,:].rank()==2
 assert s.Matrix.hstack(I0,T0[:6,:]).rank()==2
 print('TRANSVERSE trace dual basis conversion:',I0.gauss_jordan_solve(T0[:6,:])[0])
 print('LONGITUDINAL trace coefficients:',T0[6:,:])
print('PASS exact transverse dual spin1/2 support equals restricted literal Algebra(17) epsilon-trace map for both chiralities.')
---
TRANSVERSE trace dual basis conversion: Matrix([[-I, 0], [0, I]])
LONGITUDINAL trace coefficients: Matrix([[-1, 0], [0, -1]])
TRANSVERSE trace dual basis conversion: Matrix([[-I, 0], [0, I]])
LONGITUDINAL trace coefficients: Matrix([[-1, 0], [0, -1]])
PASS exact transverse dual spin1/2 support equals restricted literal Algebra(17) epsilon-trace map for both chiralities.
3eb19a7456d9d788bb8ef4a48bedd31e0bb9006a204fafd0fa5c45ecaf5dd010  u10-recover/check_current_trace_cokernel_receiver851.py
b85cd0b3b4576c47a9be6f50c15886dc7728949799b94bf0f88b9aea07a283c6  u10-recover/current-trace-cokernel.log

```

## Further actual elimination of the independent four-position trace-only scalar (21:37 UTC)
B7 mathematical ACCEPT of the preceding trace receiver, signs, same-own-top derivative prescription and use of two-null Orders(5). We can reduce its remaining independent top scalar X=C(n0;barΛ,Λ,W)_3 further, using literal scalar superpartner in original Algebra(13),(14) paragraphs: Λ_a=q_a φ, barΛ_dot f=qbar_dot f barφ, and q_a barΛ_dot f=a_Q∂_{a dot f}barφ. The one-current-on-φ coefficient C(n′;φ) has output bound 4.5+3−4=3.5, parity odd, minimum odd weight3.5; hence only its ordinary degree-zero physical q′φ=Λ_q′, with no normal derivative or scalar output. Original fixed same-source identity, N∩V_{7/2}=0.

Introduce a second *plus* null n′ indexed by a′ and use Orders(5) with n0,n′ odd, remaining ordered I=[barΛ_dot f,φ,W]. Assign normal momenta p0=p′=pW=0, pφ=e4, pbarΛ=-e4. Total sum zero. For the own top numerical component, both L terms vanish since the derivative of their nonactive null slot multiplies its zero normal momentum, by the derivative/uniqueness proof of the preceding section. Thus H0′+H′0=0 at this configuration. Their homogeneous degree is 4.5+4.5+3.5+3+3.5−16=3.

The collinear little group is SU(2)_diag. W is spin3/2; a0,a′,dot f are spin1/2 (identify dotted doublet by t(p)). The product has exactly one invariant: the three spinors must be in their totally symmetric spin3/2, paired with W spin3/2. In particular it is symmetric under exchanging a0 and a′, which are both left labels. Project the H identity onto this unique scalar using the same active qW low contraction as the trace receiver. The scalar X with Λ index a′ in the spectator slot is in that invariant; its symmetrically swapped version is equal. In H0′ for the singleton B={φ}, φ is even and crosses barΛ with sign +; after collapse the odd Λ moves in front of barΛ by the H order, so reorder to desired [barΛ,Λ,W] with sign −. Hence the two H terms of B={φ} contribute −2X. All field outputs here have the precise fixed derivative coordinates and signs.

Inspect all other incident B in I (normal scalar projection only):
- B={barΛ}: the only constant output is q′barΛ=a_Q∂barφ, and the one-normal-derivative output is a charged weight3 scalar (possibly different scalar charge-2 copies, all spin0). Since inside collapse normal/total momenta are collinear, either read couples a′ and dot f to little-group spin0. The remaining outer C(n0;scalar,φ,W) on its collinear momenta pairs a0 with W, whose spins are 1+2 and contain no scalar. It therefore contributes zero. This argument does not assign any value to the unknown normal coefficient.
- B={W}: inner constant top4 spin2 part cannot couple to a0 and barΛ spin1/2 (max spin1) with φ spin0. The spin1 part is derivative R by Algebra(9) and previous b,v reduction; merged momentum p′+pW=0, so its derivative field read is zero in the scalar normal coefficient. Its only possible normal-linear coefficient b also evaluates at zero inner normal momentum by Orders(2), so zero. No assumption v=0.
- B={φ,W}: bound 4.5+3+3.5−8=3, parity even, charge2, output can only be charged weight3 scalar with normal-degree0, but a′×W=(2,0)⊕(1,0), φ scalar, so no Hom. Numerical inner output is excluded in H by Orders, even if present. Thus zero. For B=all of I, bound 4.5+3.5+3+3.5−12=2.5, parity odd, no odd output and no number, hence zero.
- B={barΛ,φ}: inner even neutral output at bound3 is the vector R (a′×barΛ is (1/2,1/2); no derivative). Its outer C(n0;innerR,W) is an actual THREE-position coefficient at bound3, with full normal degree3 in the scalar part. This is a genuinely smaller source/contact composition, not evaluated. No permutation sign: B is initially first two labels.
- B={barΛ,W}: inner odd output at bound3.5 is actual V_{7/2} with its fixed charge, normal-degree0. Its outer C(n0;inner odd,φ) is another actual THREE-position coefficient at bound3, degree3 scalar. Move W across φ even, sign +. No need independent top4 field normalization.

Therefore let H_rest denote precisely the last two B terms in each of H0′ and H′0, with the original same momentum and scalar projection. The exact identity gives X=H_rest/2; equivalently one orientation's two terms after projection because the unique scalar is symmetric under a0↔a′. This eliminates the independent four-position trace-only top contact in the exceptional scalar receiver in favor of lower THREE-position contact compositions. Combining with the preceding trace expansion and two-null H receivers gives a finite lower-source reduction of the original exceptional own scalar coefficient, no arbitrary direct numerical choice. Remaining three-position inner/outer coefficients are actual fixed-reference data; we have not solved them, and any possible cancellation with other contact terms must use their same-source values. This is a structural source reduction, not proof the full Ward completion exists or a U1 score change.

## One surviving lower composition and its literal longitudinal receiver (21:39 UTC)
B7 ACCEPTED the full trace X elimination and the following further refinement. Inner B={barΛ,φ} has merged momentum pbarΛ+pφ=0 and every outer momentum (n0,W) is zero. Its constant R output has no normal derivatives; thus outer own homogeneous degree-three scalar is evaluated at the zero tuple and must vanish. Only B={barΛ,W} survives. Its constant odd V_{7/2} output has charge -1 and input S_+⊗Sym³S_+⊗S_-=(2,1/2)⊕(1,1/2); only (1,1/2) exists in original V_{7/2} of this charge, a unique irreducible gamma-traceless current J^TL direction. By weight no normal derivative and no number. Denote its one actual coefficient k in the fixed Spin map; k not evaluated. Thus X equals the single oriented lower composition C(n0; C(n′;barΛ,W)_{J^TL}, φ)_3 after the unique scalar projection (the symmetrically exchanged orientation gives the same). This is one constant k times the actual outer C(n0;J^TL,φ) scalar receiver, with all fixed spin intertwiners, no independent top-four coefficient.

At the outer p_inner=-e4, pφ=e4, p0=0, the only little-group invariant is active S_+ paired with the spin1/2 component of J^TL. The longitudinal fourth-vector component is a nonzero intertwiner to that spin1/2: its kernel in gamma-traceless vector-spinors is exactly the transverse spin3/2. Hence choose normalization of the outer scalar Y via J^TL_{4,a} (the corresponding finite spin contraction in X fixed, nonzero basis factor can be absorbed in k). Actual inverse-t arithmetic now checks directly Σ_{β,dotβ} (t^{-1})_{4,βdotβ} ε_{aβ} barΛ_dotβ=(1/2)barΛ_dot a in this basis. Thus J^TL_4=J_4−(r/2)barΛ, a literal V7/2 equality. At merged p=-e4 its normal J4 coefficient is -n″ for the corresponding plus divergence. The exact scalar receiver with derivative/top bounds is
 Y = -C(n0;n″,φ)_4 - (r/2) C(n0;barΛ,φ)_3,
with fixed vector/spinor identification and scalar contraction. For C(n0;n″,φ), apply Orders(5) with I={φ}, both nulls plus, p0=0,p″=-e4,pφ=e4. Reverse L term C(n″;n0,φ) vanishes by p0. H0″=C(n0;Λ_{a″}), merged momentum p″+pφ=0 and outer p0=0, so homogeneous scalar degree4 vanishes. H″0=C(n″;Λ_{a0}), merged momentum p0+pφ=e4, outer p″=-e4; this is the sole remaining two-position degree4 numerical contact. C(n;φ) is exactly Λ with no normal coefficient by the previous bound. Hence
 Y = -C(n″;Λ_{a0})_4 -(r/2) C(n0;barΛ,φ)_3.
This reduces the surviving X receiver to the single actual k and one two-position fourth-degree scalar and one three-position third-degree scalar, all in lowest bilinear/current physical fields with no W in the outer pair/triad. Precise signs use test derivative convention. Values remain actual quantitative sources, not determined by this algebra. The two-position degree4 scalar can be measured by the same quartic normal test (n,Λ) instead of (n,barJ), and the triple scalar by cubic divided monomial in normal coordinates and Contacts §2. These remain separated from U1 score or full Ward completion.

Updated exact checker file check_current_trace_cokernel_receiver851.py SHA 0b216333e67d1929d936579c3303575768ae5fb078da3cceadda728cf86218eb (append the following to the above previously frozen script):
```python
Jtrace4=s.Matrix(2,2,lambda a,db:sum(ti[3,2*b+db]*E[a,b] for b in B))
assert Jtrace4==s.eye(2)/2
print('PASS literal inverse t current trace subtraction in fourth vector component: JTL4=J4−(r/2)barLambda.')
```
Replayed exit0, log SHA 1d1ca295e5fb4380974b0591692b324c1e4b1d12851ee056c8774a860fdf4c1e, prior three lines PASS plus last line of this check.

## Pair-divergence receiver also supplies the independent n;Lambda quartic (21:41 UTC)
B7 ACCEPTED the final Y reduction (little-group longitudinal map, inverse t trace r/2, signs, Orders(5) sole remaining H). The C(n″;Λ)_4 term is itself a literal trace of the original mixed current-pair degree4 divergence: bar J epsilon trace is -2 bar r Λ (Algebra(17), no null on V7/2; nonzero bar r under original anomaly theorem). On a local pair polynomial difference with five coefficients A,B,C_,D,E at p=e4 from the preceding lower-pair note, contract P_{4ν}^{a dot f} with the *full* Tminus_{ν dot f, β} trace over all four ν, rather than transverse alone. Exact actual gamma/C arithmetic gives [4,4,1,1,1] times epsilon_{aβ}, hence the degree4 C(n;Λ) read is -(4A+4B+C_+D+E)/(2 bar r) times epsilon in this sign convention. For actual fixed T the relative local polynomial is against the same Ward-clean extension; otherwise subtract its base degree4 contact as previously explained. In particular a valid complete first-current homogeneous degree4 Ward extension kills this entire n;Λ scalar, not only the transverse combination A+B. After that compatible lower pair completion, X's surviving low receiver is the one inner k times actual C(n0;barΛ,φ)_3 (with r/2 and fixed spin contraction). This establishes that n;Λ is no additional independent scalar contact family. The actual remaining field k and scalar C(n0;barΛ,φ) are not evaluated, and no equality of schemes or physical score claim is made.

Final exact updated checker check_current_trace_cokernel_receiver851.py SHA d8d35d0792880d09503aeff5d13e580fdb56de068eb0cc457af1ed35e760c61c, exit0; log current-trace-cokernel.log SHA cdc6a59c1055cb9dc6707947d2b0ad62a9471fa154dd983f06a61d987fc0e157. Append following to previous frozen version:
```python
delta=lambda i,j:int(i==j)
basis=[lambda r,n:G[r]*G[3]*G[n],lambda r,n:delta(r,3)*G[n],lambda r,n:delta(n,3)*G[r],lambda r,n:delta(r,n)*G[3],lambda r,n:delta(r,3)*delta(n,3)*G[3]]
for f,c in zip(basis,[4,4,1,1,1]):
 z=sum(((f(3,n)*Ci)[:2,2:]*Tminus[2*n:2*n+2,:] for n in range(4)),s.zeros(2))
 assert z==c*E
print('PASS full trace of plus divergence on lower mixed pair: [4,4,1,1,1] times epsilon, hence Lambda read from the same current-pair Ward defect.')
```

## Inner coefficient k is already fixed by actual b,v (21:42 UTC)
No independent k source is needed. C(n_a;barΛ_dot f,W) is literally -(1/(2r)) times the full epsilon trace of C(n_a;J_e,W) over μ,e, by original Algebra(17) and N∩V7/2=0, with actual nonzero r. The earlier source recovery from Orders(5) gives this weight3.5 contact as q0(B1)+q1(B0)/2+D(A0). On the present trace-output Hom only q_aW spin1 component survives: the spin2 input paired with barΛ dotted spin1/2 would have (2,1/2), absent in the target V7/2. Thus D(A0) contributes only the literal derivative-R term v. In the actual gamma basis of the previous recoupling, the two output arrays before -(1/(2r)) are
 column 1 = Σ_{μ,e,ρ} Tplus_{μe,dot f} K_{e;W,μρ} q_a R_ρ,
 column 2 = Σ_{μ,e,ρ} Tplus_{μe,dot f} K_{a;W,μρ} q_e R_ρ.
They multiply b and (b/2+v) respectively. The exact script evaluates all components in the actual vector-current dictionary using MP=(1/3)J+(2/3)swap, and checks the linear forms annihilate complementary trace-spinor output. The resulting finite map has rank 1 with column1 identically zero, column2 nonzero (example coefficient 2i at explicit component). Hence the literal J^TL output coefficient k is proportional to -(b/2+v)/(2r), with the nonzero fixed invariant tensor normalization given by column2. No new independent k, and no assumed value of b,v. The previous Y receiver and all fixed-source signs remain; the trace-only X thus depends just on b,v, actual low-field n;barΛ,φ cubic scalar, and the same lower current-pair quartic divergence. This does not solve that actual scalar or prove a compatible choice of b. It identifies a smaller finite same-source list for quantitative evaluation.

Exact checker depends on the earlier fixed trace and recoupling files (paths retained). Receipt:
```python
exec(open('u10-recover/check_current_trace_cokernel_receiver851.py').read().split('for I0,T0')[0])
from functools import lru_cache
K=lru_cache(None)(K); MP=lru_cache(None)(MP)
rows=[]
for a,f,b,c,d,sig,eout in product(B,B,B,B,B,range(4),B):
 v1=v2=0
 for mu,e,rho in product(range(4),B,range(4)):
  w=Tplus[2*mu+e,f]
  if not w:continue
  v1+=w*K(e,b,c,d,mu,rho)*MP(rho,a,sig,eout)
  v2+=w*K(a,b,c,d,mu,rho)*MP(rho,e,sig,eout)
 rows.append(((a,f,b,c,d,sig,eout),[s.simplify(v1),s.simplify(v2)]))
M=s.Matrix([row for k,row in rows]); print('rank',M.rank(),'nullspace',M.nullspace())
print('example',next((k,v) for k,v in rows if any(v)))
# Contract output coefficients with complementary spin1/2 trace subspace tensor; check that result vanishes
# because scalar contact vector is a coefficient functional on actual JTL, not its trace part.
Q=s.Matrix(8,2,lambda i,o:sum(ti[i//2,2*b+o]*E[i%2,b] for b in B))
for col in range(2):
 for a,f,b,c,d in product(B,repeat=5):
  vec=s.Matrix([v[col] for k,v in rows if k[:5]==(a,f,b,c,d)])
  assert vec.T*Q==s.zeros(1,2)
print('PASS each lower trace-merger contribution is the literal gamma-traceless J direction.')
---
rank 1 nullspace [Matrix([
[1],
[0]])]
example ((0, 0, 0, 0, 1, 0, 0), [0, 2*I])
PASS each lower trace-merger contribution is the literal gamma-traceless J direction.
15b42bbbfa3e2af957117eb706dfb3f72e75a2e17d60a04b1da660f3d2856f9e  u10-recover/check_inner_k_trace_from_bv851.py
7e2d8ace7dbf11566318b9d56801cfacb83bcd248b7ae001c8b5f5e8dc86224f  u10-recover/inner-k-trace.log

```

## Exact finite actual reads for the remaining b and low cubic scalar Z
The prior same-reference W-current one-normal coefficient b has a direct Contacts §2 detector, no arbitrary finite choice. In the two-position n_a,W_{bcd} pair, take weighted center z=(x+y)/2, normal u=x-y, and test Φ=g(z)u_μχ(u), χ=1 near zero. Use a separated connected spectator R_ρ(h) with reflected positive norm at this profile. Joint top bound4 and normal degree1 force output weight3; the only charge-neutral even vector is R and the spin1 intertwiner K was fixed above. Normal-degree-zero field outputs are killed by the test, and numerical outputs disappear in the connected read. Thus the actual connected expectation of T(n_a,W)(Φ) with that spectator is b K_{a;bcd,μσ} times the measured R_σ(g),R_ρ(h) Gram. A finite nonzero projected polarization and inverse Gram isolate b; R free leading nonnull/actual nonnull established in Algebra Step1 and current normalization. This is separate from v's earlier noncoincident physical WJ detector. Their combination b/2+v cannot be evaluated by setting b to an admissible scheme value while describing fixed T.

For Z=C(n0;barΛ,φ)_3 at p0=0,pbarΛ=-e4,pφ=e4, choose weighted center z=(x0+x1+x2)/3 and u=x2-x1. The joint test Φ=g(z)u_4³χ/3!, ∫g=1, with χ compact smooth one near zero, has d_i u coefficients (0,-1,+1), so its cubic normal derivative isolates exactly the collinear homogeneous own scalar combination. Contacts (1),(2), §2 then give Z as the literal W=1 expectation of T(n0,barΛ,φ)(Φ) minus its two proper-sublist contributions. These are C(n0;barΛ) with remaining φ and C(n0;φ)=Λ with remaining barΛ, ordered by the original contact prescription. The first includes actual degree-zero a_Q∂barφ and possible degree-one charge2 scalar normal terms, with no higher nonnumeric output by weight; the second is exact fixed Λ. In ordered input list [barΛ odd,φ even], moving the even φ to front has no sign, but if the merged Λ is subsequently reordered behind barΛ then the fermion sign is minus. All lower own field/jet terms at the final total diagonal are killed by the cubic normal test; scalar values are actual same denominator. This supplies an explicit finite source functional for Z, not its numerical value.

Potential shortcut is to put the active n0 profile equal to one around both spectator supports and use global Q-annihilated vacuum to set the left flux expectation zero, expressing Z entirely in actual lower scalar/fermion pair contacts. Existing original physical-charge source does not quite supply that shortcut: Physical Charges §3 defines E from words in disjoint time slabs, and Norm Charges Lemma1/Theorem1 concerns P_loc Ω generated by real-time smeared field polynomials. The particular completed coincident pair T(barΛ,φ) with joint profile still needs same-history comparison/energy-domain transfer into that charge core, or a direct compact-flux bound on it. No inference of a coincident Ward identity from separated QΩ=0 is made. The actual direct triple test above avoids this assumption and identifies the exact remaining measured source.
