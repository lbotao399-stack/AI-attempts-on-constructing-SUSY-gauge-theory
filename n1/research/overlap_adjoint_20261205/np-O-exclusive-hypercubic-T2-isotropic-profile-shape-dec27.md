# Exclusive finite-group chiral T2 source for a spatially isotropic O shape
27 December 2026 UTC. Signed Dot weak-order lane. Research only. Actual Fields62a24320746e84e9a011578754baed6f9886bbbd, Short405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2 (3),(4),(8), FE674823e519b703f01a1f50f78ac91f3258a65b38, Symmetry3d37f7dc1b91786a7556e9a66f32785911267f97 Thm3 and Eq(17), original finite signed group/charge equivariant columns. Exact integer character enumeration below, no physical numerical simulation. Complements np-Fdual-common-column-grade2-linked-cancellation-dec27.md and direct local derivative reader. No score, no absolute O/literal density normalization.

## 1. Exact H restriction and exclusive subspace
Let H be the 192 determinant+1 signed coordinate permutations in four Euclidean dimensions. Use Λ² basis (01,02,03,12,13,23) and selfdual/anti selfdual orthogonal bases (normalization 1/√2 implicit)
 L=(01+23,02−13,03+12), R=(01−23,02+13,03−12).
Each induced H action on L,R is a 3×3 signed permutation matrix A,B. The traceless symmetric square (spin2) splits into diagonal trace-free 2D E and symmetric offdiagonal 3D T2; invariant under every signed permutation. For 3×3 signed permutation S,
   χ_V(S)=tr S,
   χ_E(S)=Σ_i |S_ii|−1,
   χ_T2(S)=((tr S)^2+tr(S²))/2−1−χ_E(S).
Mixed (1,1) character is χ_V(A)χ_V(B); (1,0),(0,1) are vector characters and scalar1. This is ordinary SO4 action, no spinor-lift sign ambiguity for even tensors.

Exact enumeration all permutations p of 4, signs σ∈{±1}^4 constrained sign(p)Πσ=+1. Construct Λ² matrix M by send basis e_i∧e_j to σ_iσ_j e_{p(i)}∧e_{p(j)}, reorder with sign. If X,Y are 3×6 integer matrices of the displayed L/R bases, A=X M X^T/2, B=Y M Y^T/2. Every entry integer 0,±1. The following complete character tuple census (multiplicity, χ_LE,χ_LT2,χ_RE,χ_RT2,χ_mixed,χ_Lvec,χ_Rvec,χ_scalar) was computed with exact integer arithmetic:
  2: (2,3,2,3,9,3,3,1)
 18: (2,-1,2,-1,1,-1,-1,1)
 24: (0,1,0,1,1,-1,-1,1)
 24: (0,-1,0,-1,1,1,1,1)
 64: (-1,0,-1,0,0,0,0,1)
  6: (2,-1,2,3,-3,-1,3,1)
  6: (2,3,2,-1,-3,3,-1,1)
 24: (0,-1,0,1,-1,1,-1,1)
 24: (0,1,0,-1,-1,-1,1,1).
Counts sum192. Dot products /192 yield Gram
 [1,0,1,0,0,0,0,0;
  0,1,0,0,0,0,0,0;
  1,0,1,0,0,0,0,0;
  0,0,0,1,0,0,0,0;
  0,0,0,0,2,0,0,0;
  0,0,0,0,0,1,0,0;
  0,0,0,0,0,0,1,0;
  0,0,0,0,0,0,0,1].
Thus E_L ≅ E_R, but T2_L and T2_R are distinct complex irreducibles of multiplicity one; T2_L orthogonal to every other listed rep. This statement is for full H, not merely spatial cubic subgroup.

Free even neutral gauge-invariant total≤4 source quotient consists of the curvature bilinears Sym²(L⊕R)=(2,0)⊕(0,2)⊕(1,1)⊕2(0,0), and neutral opposite-chirality spin bilinear with one derivative or profile derivative: (1/2,1/2)×(1/2,1/2)=(1,1)⊕(1,0)⊕(0,1)⊕(0,0). Neutral w3 vector possible; same-chirality bilinears charge2 excluded by exact residual Z4. Free EOM/profile quotient can remove pieces but cannot add an extra T2_L copy. No other gauge-invariant pure SYM monomial of these total weights has chiral spin2. Thus T2_L occurs precisely once, in O_L=(2,0). This direct finite-group count avoids assuming no hypercubic mixing for arbitrary highest-weight V4 source: E_L IS shared by opposite chirality, so such an assumption would be false.

## 2. Exact common gauge Born O component and isotropic norm comparison
Take V=Tr(F^+_1 F^+_2) (offdiagonal selfdual component) and its T2_L orbit. Complete actual common I_q V field column with all exact P-read, induced lower/profile/zero-read, source masks, no raw clover substitution. Original I_q equivariance under proper signed group and exact Z4, FE moving-null character equality, and Symmetry Thm3 equality of physical Spin4 representation to free one imply the image of this T2_L irreducible lies solely in the physical (2,0) tensor copy. Its exact intertwiner into that tensor is scalar by complex Schur and multiplicity-one, with the canonical displayed H tensor identification. It is nonzero by Short free Gram at interior q. Thus I_q V=m_q O_V in the exact centered physical source quotient, for one nonzero scalar independent of profile. No unknown continuous rotation projector or q-dependent spin2 direction is needed for that chosen component. There is an analogous odd-density fixed gauge Born representative Fdual from prior note. Improper reflection exchanges L and R and the actual OS adjoint of V is the corresponding mirror, with native phase.

To compare the user's distinguished highest component O_{++++}, choose one fixed **spatially rotationally invariant** compact positive-time profile h(t,|x|) (time support positive). Reflection and every spatial SO3 rotation commute; derivative profile −x·∇h also preserves this invariance. The physical selected invariant vacuum and spin2 irreducibility under the diagonal spatial SO3 imply both sesquilinear pairings 
   ⟨O_v(h_r), O_w(h_r)⟩ and ⟨O_v(h_r), O_w((−x·∇h)_r)⟩
are scalar multiples of the same standard spin2 Hermitian form, even though the second scalar may be signed/complex. Thus all nonzero polarization components have the exact same normalized B/C profile derivative and fixed-radius shape ratio (constant tensor norm cancels). With this declared isotropic spatial profile, V offdiagonal common source therefore computes the highest O++++ shape without q-dependent projector orientation. Nothing requires changing the O_ref physical tensor or its Ward coefficient. For an arbitrary already fixed anisotropic h, this polarization replacement is not justified; keep its actual v_q or explicitly declare a different operational profile. The scalar density side arbitrary fixed profile remains unchanged. No absolute O norm, κ, or scale-dependent m_q follows from this shortcut.

## 3. Consequence for native finite-order model
For the spatially isotropic declared diagnostic scheme, the direct same-q derivative (or adjacent profile telescope) now needs two FIXED pure gauge Born polynomial source directions: offdiagonal selfdual T2 and Fdual pseudoscalar, each a complete renormalized common column. Their exact multiplicative physical normalization cancels at fixed q. This removes an uncertain finite inverse physical Spin4 projector orientation from the local grade4 shape problem. All actual microscopic source-profile, lower-read and joined exterior corrections still retained; the raw finite N3 clover evaluator alone does not compute these completed source shapes. The dynamic grade4 two-mark coefficient and its linked rate, actual weak model and good-state/scale coverage remain necessary. This is an exact symmetry simplification, not a chiral nonrenormalization theorem.

## 4. Exact bare gauge-only same-profile ratio in the exclusive channel
Fields(3)–(5) raw read at N: for weight4,k=0, pure gauge T2 source has two undifferentiated clovers, color δ, and no single-adjoint color invariant. Its exact top read is the specified bilinear curvature component, lower reads zero. The H-equivariant raw right inverse cannot add spin or different tensor sources in T2 (none at this weight); any algebraic zero among the gauge quadratic products in this unique tensor component vanishes as the same polynomial of actual clover Lie vectors. Thus at bare start the original D_N column in this channel is the corresponding raw pure gauge clover polynomial (up to the fixed coordinate convention), with no initial indicator, as Fields Lemma2 and Marked §2 explicitly allow.

Columns(6),(7) are full weighted local/profile column maps. The entire neutral even total≤4 H_T2,L sector contains just this one 3D irreducible, including every possible lower profile: derivative w3 vector belongs to (1,1),(1,0),(0,1),(0,0), orthogonal T2. The exact H-equivariant map L_{N,r0} in this irrep is therefore scalar, nonzero by invertibility, on the chosen physical component. The finite-cutoff defining field at reference r0 is a_{r0}^4 D_N L_{N,r0}v on each external profile, exactly the same global scalar times the bare pure gauge stencil. Hence its reflected Gram ratio and derivative-profile ratio cancel that scalar even at finite N, BEFORE cutoff-first limit. No claim of raw absolute O amplitude is made. The cutoff-first and volume limit of the actual physical columns is the existing one; at each finite N complete raw coefficient and original tail/flag history still included. For spatially isotropic declared h, physical O_T2 shape equals highest O shape as §2.

This yields a concrete gauge-only direct estimator for the fixed-profile Htop: use bare exclusive O_T2 clover quadratic and literal unquartered ν_N (divide4 if desired, same ratio) on the two profile scales. The second field's physical local limit is the adopted #1018 literal density. Both marks are ordinary bounded gauge functions at fixed N (with original normalization constants), so full original signed massless Pfaffian is their common weight, and all spin-induced source effects are implicit in this gauge measure, not dropped. If means are not zero use centered unnormalized numerator Z_N A_N−B_N B_N^R for each; the common Z_N factors cancel in the product ratio before cutoff. Actual cutoff-first then selected period limit, with existing literal source transfer and chosen-state qualification. This is not a claim that a raw coarse Fdual (or arbitrary anisotropic raw O highest stencil) equals physical field. It bypasses explicit spin-source computational joins only for the exact direct estimator, not the need for rigorous native weak4 multiscale model or sufficient numerical precision to read the coefficient.
