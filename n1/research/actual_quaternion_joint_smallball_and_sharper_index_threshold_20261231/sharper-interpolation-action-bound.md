# Exact sharp linear curvature jet of path-symmetrized Grassmannian link interpolation

This is a candidate toward quantitative fixed-cap Wilson action comparison, not yet such a comparison. It extends U13 actual exterior quaternion-line interpolation, changing only the short pair transports to their symmetric path average. The matrix M need not use unitary blocks: Hermitian/quaternionic and near rank2 suffice. Original nearest-edge holonomies remain exact.

## 1. Local linear jet of universal connection

On a raw unit cube let λ_v=θ_v²=∏_i λ_{v_i}(x_i), λ_0=1−λ, λ_1=λ, θ as U13 smooth square-root hats. For each pair v,w choose average over all permutations of the coordinate directions differing between them, transporting w→v (reverse convention for adjoint pair). This matrix is a convex average of true SU2 path transports and hence quaternionic, reversed pair adjoint. On an elementary edge it is the literal original transport. At flat link U=I, M0=J0 J0† with components J0_v=θ_v I. Let L_{vw}=−L_{wv} be the first infinitesimal anti-Hermitian path-average log (actual infinitesimal oriented edge sum), so M'_{vw}=θ_v θ_w L_{vw}.

The first derivative of actual Riesz projector of M at rank2 P0 is P'=P0 M' (I−P0)+(I−P0)M'P0 (unit spectral gap). Canonical local frame J=P J0(J0†P J0)^−1/2 has first derivative Y=(I−P0)M'J0. Since Σ_{vw}λ_vλ_w L_{vw}=0, Y_v=θ_v Σ_w λ_w L_{vw}. Exact J0†Y=0. Universal connection in this frame A=J†dJ has first jet
A' = J0†dY+Y†dJ0 = −2 Σ_v θ_v dθ_v Σ_w λ_w L_{vw} = −Σ_{vw} dλ_v λ_w L_{vw}.
Consequently F'=dA'=Σ_{vw} dλ_v∧dλ_w L_{vw}; for coordinate μν,
F'_{μν}=2 Σ_{vw} (∂μλ_v)(∂νλ_w) L_{vw}.
Here an infinitesimal elementary transport a_i(v) is oriented v→v+e_i, so A' on that edge equals −λ' a_i, consistent with parallel transport exp(+a_i). Overall F' sign below follows this convention; norm unchanged.

## 2. Exact tensor plaquette identity

Interpret vertex sums as independent Bernoulli v_i,w_i with probabilities λ_i except derivative coordinates v_μ,w_ν have signed differences and factors λ'_μ, λ'_ν. Expand each path log into its oriented elementary edge contributions, one per differing coordinate. Uniformly random ordering is equivalently choose a uniform permutation of all four coordinates, ignoring those that do not differ.

For a direction α≠μ,ν, the traversal sign v_α−w_α has mean zero because both coordinates have same Bernoulli law, while the elementary edge base transverse coordinates do not depend on v_α,w_α or sign of crossing. Thus these terms cancel exactly. For α=μ, summing the signed derivative v_μ times v_μ−w_μ gives +1; at the moment μ is traversed, coordinate ν is w_ν if ν comes after μ, otherwise v_ν. The derivative w_ν sum therefore contributes precisely probability1/2 times the transverse difference Δ_ν a_μ. Likewise α=ν: signed derivative w_ν times v_ν−w_ν gives −1, and μ coordinate is v_μ when μ comes before ν, yielding −1/2 Δ_μ a_ν. For each remaining transverse coordinate, either Bernoulli v_i or w_i has the same law λ_i, independently; path ordering does not change their product distribution. It follows exactly
F'_{μν}(x) = −λ'_μ(x_μ) λ'_ν(x_ν) Σ_{b transverse∈{0,1}²} [∏_{i transverse} λ_{b_i}(x_i)] (Δ_μ a_ν−Δ_ν a_μ)(b).
This is the standard tensor interpolation of actual linearized plaquette curvature, with no derivative in unrelated gauge components or path-count loss.

## 3. Sharp energy first-jet constant and remaining nonlinear problem

Set I_λ=∫_0^1 (λ')², assume λ(1−t)=1−λ(t), so ∫λ=1/2. Jensen over the transverse Bernoulli weights, then integrate cube:
∫_C |F'_{μν}|² ≤ I_λ² (1/4) Σ_{four transverse μν faces of C}|curl a(face)|².
Each elementary plaquette is incident to four unit cubes, hence Σ_C∫_C Σ_{μ<ν}|F'_{μν}|² ≤ I_λ² Σ_p |curl a(p)|². For λ=sin²(πt/2), I_λ=π²/8 and I_λ²=π⁴/64≈1.52. Smooth hats constant near endpoints and with symmetric λ may approximate λ=t in H1, while θ=√λ smooth, making I_λ arbitrarily close to1 (derivative bounds remain fixed after choosing one approximation). The exact first-jet energy therefore does not inherently lose a large factor.

The actual nonlinear curvature of P still differs from this linear component by O(local chord²) on each sufficiently weak cube by analytic finite-dimensional projector and local rooted link log. To prove an explicit fixed original cap estimate below the translation threshold, one must bound this nonlinear remainder with numerical constants at the actual collar, preserve the projection gap on every cube, and relate full interpolation curvature to actual nonlinear plaquette logs. None of these sharp numerical estimates is supplied merely by the exterior qualitative C ε_C proof or the linear identity. Even a sharp geometric topological action lower would still need actual overlap/geometric index identification and nonzero index for the particular dislocation; balanced accidental zero pairs remain. No cap retune or action lower inference.

## 4. Exact six-swap gap and explicit (insufficient) nonlinear bounds

Let δ denote the maximum fundamental operator chord ||U_p−I|| on a cube. Choose increasing-coordinate root paths from the lower vertex o. For any pair shortest path w→v, the closed word o→w→v→o traverses each coordinate either zero times or twice with opposite signs. Cancel the pairs by interchanging interlaced distinct-axis steps: choose a pair with no complete pair strictly between its endpoints, move one endpoint across the intervening single endpoints, cancel, and repeat. Each unordered axis pair is interchanged at most once. Swaps remain inside the unit cube because coordinate movements in distinct axes commute as geometric steps. There are at most six actual plaquette swaps, so in this true root gauge every pair transport, and its symmetric average, differs from I by ≤ε=6δ. The weighted matrix error satisfies ||M−P0||≤ε by Schur with θ weights (or weighted pair Cauchy-Schwarz). Thus if δ<1/12 then the actual global rank2 Riesz projector is well-defined on every cube with gap≥1−12δ, including true original collar IF its fundamental normalization matches that δ. No need to assume linkwise global gauge or invent finer field. This bound is independent of θ derivative.

Here is an explicit local nonlinear bound, but its constants do NOT establish the needed sharp action estimate. It indicates where crude finite-dimensional estimates lose the physical margin.

On one cube use p_i=λ(x_i) and product weights λ_v. Each derivative D_i=∂/∂p_i has Σ|D_i λ_v|=2. Set E_vw=U_vw−I in the local root gauge. Quaternionic Hermitian average implies ||E_vw||≤ε and |Re E_vw|≤ε²/2 (each constituent unitary pair path has chord≤ε). The top eigenvalue Λ is real, has multiplicity one as quaternionic eigenvalue, satisfies l=1−ε²/2≤Λ≤1, by Rayleigh on flat θ and absolute weighted Schur. A positive-real weighted mean frame can be written J_v=θ_v S(1+h_v), Σλ_v h_v=0, S²=(1+Σλ|h|²)^-1, with exact equations
Λ(1+h_v)=1+e_v+Σ_w λ_w E_vw h_w,
e_v=Σ_w λ_w E_vw.
This follows by dividing the quaternionic normalized eigenvector frame by its nonzero mean; nonzero mean is guaranteed by ||M−P0||<1/2. Interior p derivatives are analytic; boundary values extend by the displayed weighted eigenproblem. Define
H=(ε+ε²/2)/(l−ε), R=(ε²+ε H)/l, U=2R+H².
Then sup|h_v|≤H by the eigen equation, and sup|Re h_v|≤R by taking real part. In particular |||1+h|²−1||∞≤U. Eigenvalue derivative in p_i is exact D_iΛ=Λ Σ_v (D_iλ_v)|S(1+h_v)|² (differentiate symmetric θ factors and eigen equation). Hence |D_iΛ|≤2U, since ΣDλ=0 and S²≤1. Differentiating the exact h equation gives
sup|D_i h|≤X=(2ε+2εH+2U(1+H))/(l−ε).
Its imaginary part satisfies
sup|Im(D_i h−D_i e)|≤J=(ε³+2εH+εX+2U H)/l,
where the first term bounds (1−Λ) D_i e; D_iΛ only contributes via Im h. Also |D_i S²|≤2H²+2HX=:Y.

Actual frame connection in p coordinates is A_i=S² Im[−Σ(D_iλ)h+Σλ bar h D_i h], using mean zero and normalized frame. Thus |A_i|≤2H+HX=:Z. Its curvature component F_ij=D_iA_j−D_jA_i+[A_i,A_j]. Differentiate exterior forms to avoid second derivatives of h and S. Compare with F^E_ij=Im Σ[(D_iλ)D_j e−(D_jλ)D_i e], the first-jet formula with Im E instead of actual linear path sums. Direct triangle yields
|F_ij−F^E_ij| ≤ 4J+H²(8ε)+4HX+2X²+2Y Z+2 Z².
Explanation: first term imaginary derivative h−e; second normalization error S²−1 times ||F^E||≤8ε; third dλ times bar h dh; fourth λ dbar h∧dh; fifth dS²∧A/S²; sixth quaternion commutator. In physical coordinate derivatives multiply by λ'(x_i)λ'(x_j). This is an explicit O(ε²) remainder using no cap asymptotics, but for δ=1/120 fundamental, ε=.05, its crude size is about .15 or larger per p curvature component, well above the elementary plaquette scale δ. Even before replacing Im E by the linear path log/curl, these raw absolute constants do not give the desired energy ratio <~2.8 (continuum topological action 2π² divided by physical threshold 32π²/45). They are not used to infer an original-cap energy threshold. Further cancellations in the nonlinear quaternion commutator terms or a different interpolation would be necessary.

## 5. Exact weighted spectral curvature identity (no frame derivatives)

There is a cleaner exact formula which may avoid the losses of §4. On the interior of a unit cube let B_i be the real diagonal matrix with entries ∂_iθ_v/θ_v (zero hats can be handled by limits). Then M_i=B_i M+M B_i exactly because actual pair transports are independent of the continuum coordinates. Let P=JJ† be the top quaternionic line, Q=I−P, Λ its eigenvalue, N=QMQ. Differentiating M J=Λ J and projecting Q gives
Q ∂_i J=(Λ−N)^−1 Q M_i J=(Λ−N)^−1(Λ+N) Q B_i J.
The connection curvature is intrinsic, F_ij=(∂_iJ)†Q ∂_j J−(i↔j). Define C=(Λ+N)(Λ−N)^−1 on Q. Thus
F_ij=J† B_i Q C² Q B_j J−(i↔j).
The term C² replaced by I is exactly zero: B_i and B_j commute; J† B_i B_j J and J† B_i J are real scalar multiples of the quaternionic identity (B real scalar diagonal and J one quaternion column), so the P term commutator also zero. Consequently
F_ij=4Λ J† B_i N(Λ−N)^−2 B_j J−(i↔j).
This exact formula uses no derivatives of g_v, S or eigenvalue Λ. Its leading spectral term replaces (Λ−N)^−2 by Λ^-2; N=M−ΛP, and the P term again vanishes under antisymmetrization. With J_v=θ_v g_v, the leading contribution is exactly
F^lead_ij=(2/Λ) Σ_{vw} (∂_i λ_v)(∂_j λ_w) Im(bar g_v U_vw g_w).
This recovers the linear jet in §1 and isolates all true nonlinear errors in the actual eigenframe multipliers and the scalar spectral remainder. In particular the pure I part of U contributes only a product of two derivative-weighted means of g−1, hence quadratic in the frame defect (Σ∂λ=0).

Quantitatively ||N||≤ε by Weyl (all lower eigenvalues of M0 were zero), Λ≥l=1−ε²/2, η=ε/l<1. For x=N/Λ,
||4x(1−x)^−2−4x|| ≤4η²(2+η)/(1−η)².
So the remaining spectral term norm is ≤2||B_i J||||B_j J|| times this bound; ||B_iJ||²=Σ |∂_i θ_v|² |g_v|², bounded using §4 ||g_v||≤1+H. This is rigorous and often better than differentiating the frame, but with the crude six-swap ε=.05 and cos/sin derivative, its absolute remainder is still not a sharp action estimate. A useful improvement would exploit weighted endpoint entries of N² or cancellation of its imaginary antisymmetric part, rather than this operator norm. No original-cap threshold claim.

## 6. Genuine endpoint swap bound improves nonlinear spectral remainder from six-swap to elementary face scale

For neighboring vertices w,w' in direction i, couple the symmetric shortest path averages U_{w',z} and U_{w',w} U_{w,z}. If z_i=w_i, insert the shifted direction i uniformly among the other differing axes (rather than appending at the end); if z_i=w'_i, move its step to the end and cancel against the appended reverse edge. The remaining axes retain uniform permutation law. Each move across one other axis costs exactly one actual plaquette chord by elementary path swap. Expected number of such swaps is half the number of other differing axes, ≤3/2. Thus for EVERY z
||U_{w',z}−U_{w',w} U_{w,z}||≤(3/2)δ.
The analogous right endpoint comparison holds by adjoints. Here U_{w',w} is literal actual unitary nearest edge, whereas other pair transports are averages. This bound is independent of the root gauge and stronger than two times the crude six-swap pair bound.

Exact weighted eigenframe equation Λ g_v=Σ_z λ_z U_vz g_z gives
||g_{w'}−U_{w',w} g_w||≤(3/2)δ g_max/Λ
with g_max=sup_v|g_v|≤1+H from §4. Therefore, for each v, paired input endpoint difference satisfies
||U_{v,w'}g_{w'}−U_{v,w}g_w||≤(3/2)δ (1+1/Λ) g_max
by inserting U_{v,w'} U_{w',w}g_w and applying the right-endpoint bound; average pair U has op≤1. In particular in the actual local quaternion frame q_v=g_v/|g_v|, each nearest edge deviation is O(δ) with explicit factor: ||q_{w'}−U_{w',w}q_w||≤2·(3/2)δ g_max/(Λ g_min), g_min≥(1−H)/sqrt(1+H²); no root-tree long chord accumulation. A sharper normalization uses ||q−p||≤||g−h||/sqrt(|g||h|) for nonzero g,h, yielding factor1 instead of2 (exact norm square identity).

In §5 M B_iJ has v component (λ'_i/2) θ_v times the conditional difference between w_i=1 and w_i=0, all other coordinates averaged with the same Bernoulli weights. Since N B_iJ=Q M B_iJ, contraction by Q and Σθ²=1 give the exact bound
u_i:=||N B_iJ||≤(3/4)δ (1+1/Λ) g_max |λ'_i|.
Rewrite spectral remainder of §5 as a form with N at BOTH endpoints:
4Λ N[(Λ−N)^−2−Λ^-2] = (4/Λ) N (2Λ−N)(Λ−N)^−2 N.
Hence
||F_ij−F^lead_ij|| ≤ [8(2+η)/(Λ²(1−η)²)] u_i u_j,
η=||N||/Λ≤ε/l.
This uses actual paired endpoint curvature and preserves the product λ'_i λ'_j even near cube faces; no singular derivative of θ. For ε=6δ=.05, l=.99875, H≈.0541, u_i/|λ'_i|≤1.584δ, so spectral remainder coefficient ≤46δ²|λ'_i λ'_j| (round upward). This is around .0032 per p-component if δ=1/120, a major improvement over the raw spectral op or derivative bound in §§4–5. It still does not alone bound the full nonlinear energy: the leading spectral term includes the actual quaternion eigenframe multipliers and nonlinear path products, and a global squared-action estimate must replace max δ² per cube by δ times actual local squared plaquette sum. The endpoint swap proof also admits weighted actual face sums instead of max, but sharp constants for the full leading term remain to be derived. No completed fixed-cap physical threshold.

## 7. Global actual squared-action bound for the nonlinear spectral remainder

The endpoint coupling in §6 admits an exact weighted face sum. Let δ_p=||U_p−I|| on the actual cube and max δ. Define A_i(w,z) as the norm difference in left endpoint comparison between w_i=0 and1. Here w's other bits and all z bits are independent Bernoulli probabilities p. Couple random shortest orders as §6; A_i≤expectation of sum of actual swapped face chords. Cauchy with expected number ≤3/2 gives
E_{w,z} A_i² ≤(3/2) E_{w,z,order} Σ_{swaps} δ_p².
For each j≠i, probability w_j≠z_j is 2 p_j(1−p_j); conditional swap probability is1/2 by exchangeability of i relative j (whether inserting or removing the i step). The swapped ij plaquette has transverse coordinates each equal one of w or z bits, chosen by the independent relative order; each such bit has law p_k independently. Thus rigorously
E_{w,z} A_i² ≤(3/2) Σ_{j≠i} p_j(1−p_j) Σ_{b transverse} λ_b δ_{ij,b}².
The same right endpoint norm is A_i(w,v) by adjoints.

Use exact paired eigenframe equation and Minkowski/Jensen in the derivation of u_i from §6:
u_i ≤ (|λ'_i|/2) gmax (1+1/Λ) (E_{w,v} A_i²)^1/2.
Hence
u_i² ≤ C_u |λ'_i|² Σ_{k≠i} p_k(1−p_k) Σ_{b transverse} λ_b δ_{ik,b}²,
C_u=(3/8) gmax² (1+1/Λ)².
Also u_i²≤(3/4) C_u δ² |λ'_i|². At ε=.05, C_u≤1.68 and max prefactor≤1.26 (rounded upward).

Write C_R=8(2+η)/(Λ²(1−η)²)≤18.3. Then spectral remainder R_ij from §6 satisfies
Σ_{i<j}|R_ij|²≤(1/2) C_R² (3/4) C_u² δ² Σ_i Σ_{j≠i}|λ'_i λ'_j|² Σ_{k≠i} p_k(1−p_k) Σ_b λ_b δ_{ik,b}².
Integrate over the cube. For each ordered triple i,j,k the scalar integral with each fixed transverse b is ≤I_λ²/16: p_k(1−p_k)≤1/4, transverse factors integrate1/2 each, and if derivative j is transverse then ∫ λ'^2 λ_b=I_λ/2 by symmetric λ. Each face ik occurs in two choices of ordered i,k and three choices of j; four incident cubes. Thus globally
Σ_C∫_C Σ_{i<j}|R_ij|² ≤ (3/4) C_R² (3/4) C_u² δ² I_λ² Σ_p δ_p².
Numerically C_R≤18.3, C_u≤1.68 gives prefactor≤532, hence
||R||_{L²} ≤ 23.1 δ I_λ (Σ_p δ_p²)^1/2.
At δ=1/120 fundamental and fixed near-linear hats I_λ≈1, this spectral remainder alone costs about .193 times the linear energy norm, rather than the earlier unpayable max-chord operator estimate. The leading nonlinear term still needs its own global bound; one cannot add this to the linear formula without bounding the eigenframe/path errors. This is a genuine actual squared-action estimate for a named piece, not the whole interpolated curvature or a topological threshold.

## 8. Actual coordinate projection representation and plaquette commutator leading candidate

A cleaner algebraic approach to the remaining leading term uses no path log. On one normalized cube Hilbert space, let P_i be the true orthogonal projection onto covariantly parallel pairs along the i-direction at each fixed transverse bit. Explicit 2-by-2 quaternionic block has entries θ_{v_i}θ_{w_i} U_{vw}, with other bits equal. It is a projection because actual nearest edge is unitary and λ0+λ1=1. Then the actual symmetrized pair-path matrix M is exactly (1/24)Σ_permutation P_{π1} P_{π2} P_{π3} P_{π4}: summing intermediate bits simply changes one coordinate at each factor, and each initial/final pair gets the same weighted shortest path average, including ignored equal coordinates. Also P_i B_i P_i=0 (signed λ derivative sum0), and [P_i,B_j]=0 for j≠i. Pair commutator [P_i,P_j] has exactly the opposite-corner entries of the elementary ij face: all other entries cancel because one direction did not move. Each nonzero entry is weighted difference of the two coordinate transports, hence
||[P_i,P_j]|| ≤ δ sqrt[p_i(1−p_i)p_j(1−p_j)].
More precisely the bound may use max actual chord within its transverse face block. The commutator is literal elementary plaquette response, not a linearized log.

Define κ_i=sqrt[p_i(1−p_i)], t_i=|λ'_i|/(2κ_i), interior coordinates. From exact covariant eigenframe neighbor bound §6, h0=(3/2)δ gmax/Λ,
||(I−P_i)J||≤κ_i h0.
Put x_i=B_i P_i J, r_i=B_i(I−P_i)J. Then x_i∈ker P_i, ||x_i||≤t_i, ||r_i||≤t_i h0 by explicit two-bit formula (B_i entries −λ'/(2(1−p_i)), +λ'/(2p_i)). For α≠i, x_i approximately parallel in α:
||(I−P_α)x_i||≤t_i κ_α(h0+δ).
Proof: commute B_i with P_α, write (I−P_α)P_i=P_i(I−P_α)+[P_i,P_α]; first term uses ||B_i P_i||=t_i, and actual opposite-corner comm formula gives ||B_i[P_i,P_α]||≤t_i κ_α δ since max|B_i| κ_i≤t_i. These are quantitative actual endpoint estimates.

The leading spectral curvature of §5 is (4/Λ)[(x_i+r_i)† M (x_j+r_j)−swap]. Reordering each actual projection word with P_j at right shows ||M x_j||≤Σ_{α≠j}||[P_j,P_α]|| ||x_j||, since P_j x_j=0. Thus every r cross is genuinely quadratic in δ; the same for left using M selfadjoint. To isolate x_i† M x_j, replace the two unrelated projections P_α,P_β by I−Q_α,I−Q_β. With both replaced by I, symmetrization of remaining i,j gives exactly (1/2)x_i†[P_j,P_i]x_j (x_i† P_i=0 and P_j x_j=0). Terms with one unrelated Q have no zeroth or first order contribution: among six relative orders of i,j,α, three vanish by boundary annihilation; the other three are combinations of approximate invariance defects on BOTH sides (e.g. x_i†P_j Q_α P_i x_j, expand P_j x_i=x_i−Q_j x_i and P_i x_j=x_j−Q_i x_j, then use Q_α projection and small Q_α x_i,Q_α x_j). Similarly terms with both unrelated Q have two defects, either directly on both sides or after eliminating the i,j projection on a boundary and expanding the other. This algebra identifies the exact single elementary commutator as the only first-order term in the named leading spectral curvature.

The displayed estimates supply a concrete nonlinear comparison scheme, but a sharp integrated constant for all these quadratic defects is not yet established. In particular t_i has an endpoint weight different from λ'_i; crude op estimates on the unrelated-projection errors lose the desired cap margin and cannot be promoted to whole action comparison. The actual elementary main commutator has κ_iκ_j factor, which cancels t_i t_j to λ'_i λ'_j/4 and should give a weighted plaquette average as in §2 without log replacement. Need bound the actual x_i,x_j color factors and integrate the complete quadratic defects before any original-cap threshold.

## 9. Refined split and exact unrelated-projection drop identity

U13 points out a stronger split avoiding the endpoint t_i weight in the small parallel part. Set y_i=B_iJ, a_i=P_i y_i, z_i=(I−P_i)y_i. The explicit fiber average gives ||a_i||≤(|λ'_i|/2)h0, because its coefficient is λ'_i/2 times the genuine covariant neighboring g difference. Thus small parallel part has the same λ'_i weight as the spectral term in §7. The exact M y_j has Q component N B_jJ bounded in §6/7 and J component ΛJ c_j, c_j=J†B_jJ real; |c_j|=O(ε²)|λ'_j| from actual g magnitude variation, since ΣDλ=0. Cross terms between a_i and M y_j therefore have genuinely quadratic δ prefactors with nonsingular weights. The remaining a_i M a_j term likewise quadratic.

For z_i, directly commute Q_α through Q_i B_i, α≠i. B_i commutes Q_α, and the true endpoint g difference formula gives ||B_i Q_α J||≤t_i κ_α h0. Also true opposite-corner commutator yields ||[P_α,P_i]B_i||≤t_i κ_α δ. Consequently ||Q_α z_i||≤t_i κ_α(h0+δ), same approximate unrelated parallel estimate as x_i. Now for any sym word containing unrelated projection P_α,
<z_i, W(P_α−I)V z_j> = −<Q_α W† z_i, Q_α V z_j>
exactly, where Q_α=I−P_α. Each side is small by commuting Q_α through its short projection word and using the preceding actual elementary commutators. This removes one unrelated projection with a genuine quadratic cost and without any assumed cancellation of noncommuting long histories. Repeating for the other unrelated projection reduces to the exact single [P_j,P_i] term. This is a stronger algebraic route than separately bounding all path products; sharp integrated global constants still unpaid.

## 10. Sharper actual main/parallel/spectral quantitative constants (unrelated drop still open)

Parent pinned literal fundamental cap δ≤1/120 in original native admission. The following quantitative refinement uses that exact cap. It still leaves the unrelated-coordinate projection drop errors unpaid, so no total energy bound or geometric index inference.

In §4 at ε=6δ=.05, H<.055, R<.0053, U<.0137. Thus normalized quaternion frame magnitudes gmax²≤1+U, and gmin²≥(1−U)/(1+H²), ratio<1.016. By §6 exact nearest-edge covariant difference and exact normalization inequality, in local unit frame q_v=g_v/|g_v| each nearest link differs from I by ≤(3/2)δ gmax/(Λ gmin) <1.527 δ. Every pair path of length≤4 in this frame hence chord≤6.108δ. Its average real part≥1−κ0 with κ0=(6.108δ)²/2<.0013. The weighted eigenframe equation in this local q gauge, with positive real r_v=|g_v|, gives Λ r_v=Σ λ_w Re U^q_vw r_w and thus rmax/rmin≤1/(1−κ0). Normalized Σλ r²=1 implies r_v∈[1−κ0,(1−κ0)^−1], improving gmax<1.002, and actual r² difference ≤(1−κ0)^−2−(1−κ0)²<.0053. No derivatives of q gauge used, only per-point bounds.

Set F_i(p)=Σ_{k≠i} p_k(1−p_k) Σ_b λ_b δ_{ik,b}². Earlier §7 spectral endpoint bound u_i=||N B_iJ|| gives u_i²≤C_u λ_i'^2 F_i, C_u=(3/8)gmax²(1+Λ^-1)²<1.515. Therefore same §7 global norm spectral remainder ≤20.9δ Iλ sqrt(Σδ_p²) (improved from23.1). Small parallel part a_i=P_i B_iJ from §9 has sharper weighted bound ||a_i||²≤C_a λ_i'^2 F_i, C_a=(3/8)gmax²/Λ²<.379, using actual endpoint eigenframe and the same expected-swap squared proof.

Put y_i=B_iJ,z_i=(I−P_i)y_i. For leading curvature of §5, replacing y_i by z_i changes <y_i,M y_j> by <a_i,M y_j>+<y_i,M a_j>−<a_i,M a_j>. Split M y_j=N y_j+Λ J c_j, c_j=J† B_j J real scalar. The N and a-a pieces in the antisymmetrized F lead have pointwise upper
(8/Λ)(2 sqrt(C_a C_u)+C_a)|λ_i'λ_j'| sqrt(F_i F_j).
Use F_i≤(3/4)δ² and prior symmetric scalar face counting:
Σ_C∫ Σ_{i<j} λ_i'^2 λ_j'^2 F_i F_j ≤(9/16)δ² Iλ² Σδ_p².
Thus their global norm ≤11.5δ Iλ sqrt(Σδ_p²). For J pieces, |c_j|≤(|λ'_j|/2)(rmax²−rmin²)≤.00265 |λ'_j|, yielding upper (8*.00265 sqrt(C_a))|λ_i'λ_j'|(sqrt F_i+sqrt F_j). Since Σ∫ λ_i'^2 λ_j'^2(√F_i+√F_j)^2≤3 Iλ² Σδ², global norm <.023 Iλ sqrt(Σδ_p²). Together parallel errors <(.096+.023) Iλ sqrt(Σδ²) at literal cap.

Finally the single actual commutator main term from sym replacing unrelated projections by I is (1/2)<z_i,[P_j,P_i] z_j>, antisymmetrized with factor4/Λ. In each transverse fiber z_i has explicit norm profile t_i θ_trans times a unit orthogonal pair column with bit i weights (−θ_1,θ_0) transported, multiplied by quaternion scalar coefficient h_i=p_i g_0+(1−p_i)U_{01}g_1 of norm≤gmax. Similarly z_j. The opposite-corner entries of [P_j,P_i] each have true chord norm ≤κ_iκ_j δ_{ij,b}. Summing the four corner absolute products uses Σ_{v_i,v_j} θ_{1−v_i}² θ_{v_j}²=1, giving
|<z_i,[P_j,P_i]z_j>|≤t_i t_j κ_i κ_j gmax² Σ_b λ_b δ_{ij,b}.
Since t_i κ_i=|λ_i'|/2, the actual main antisymmetrized curvature has norm ≤(gmax²/Λ)|λ_i'λ_j'| Σ_b λ_b δ_{ij,b}. Jensen and four-corner incidence give global norm ≤1.006 Iλ sqrt(Σδ_p²). No path logarithm or linearization needed here.

Hence main+parallel+spectral pieces total global L2 norm ≤1.30 Iλ sqrt(Σδ²) with literal cap, before adding unrelated-coordinate drop. This is a meaningful sharp partial bound, but unrelated Pα removal errors of §9 still need explicit weighted integrated bound <~.3–.4 relative norm (depending fixed λ) to reach desired whole action comparison. Crude op counts are not enough; do not infer total. Even whole geometric action bound then still requires actual index equality and nonzero index.


## 11. Full geometric norm below 1.5 by integrated Bernoulli variance and exact second-drop count

This sharpens the independently accepted full bound 1.570 (U13 unrelated projection drop note §§1–3) to strictly below 1.5, retaining its pointwise sup bound unchanged. Choose one fixed smooth symmetric monotone λ with smooth square-root hats, flat near endpoints, approximating λ(x)=x in H1 and uniformly, and with sup λ'<=1.05. This can be achieved by a smooth near-linear central slope and smoothing on sufficiently short endpoint intervals. We may impose simultaneously
I=∫ λ'^2 <=1.01, J=∫ λ²(1−λ)²<=.034,
K0=∫ λ(1−λ)<=.17,
K1=∫ λ'^2 λ(1−λ) <=.17 I.
Indeed I→1,J→1/30,K0→1/6,K1→1/6 by H1/uniform approximation and fixed derivative upper. All symmetry half-integrals from §§2,7,10 and U13 work remain exact. No numerical cancellation or cap retune.

In §7 for each ordered i,j,k triple, instead of bounding p_k(1−p_k) by max 1/4, integrate it in its own coordinate: if k=j it is under λ'^2 dx, else plain dx. The two transverse Bernoulli weights λ_b integrate to half each, one possibly under λ'^2 dx (derivative j), by symmetry. The exact scalar integral bound I²/16 becomes .17 I²/4, i.e. factor .68. The other use of max F_i<=.75δ² remains unchanged. Therefore the global spectral remainder norm 20.9 δ I sqrt Σδ_p² gains factor sqrt(.68). Exactly the same integrated F_i term occurs in §10 parallel N and a-a bound and J bound: for the former retain max F_j<=.75δ² and integrate F_i as just done, for latter use (sqrt F_i+sqrt F_j)²<=2(F_i+F_j). Thus all three previously bounded global norms 20.9δ I, 11.5δ I, .023 I gain sqrt(.68). Main 1.006 I unchanged.

In U13 unrelated-drop note, the first unrelated projection drop uses exact 14 nonvanishing words of four projections, average A_i A_j<=4.173 as reviewed. After this projection already replaced by I, the sym product is exactly average of six words in remaining three projections; the I position multiplicity is constant four. The second unrelated drop therefore uses only three surviving words j i α, j α i, α j i with A_i A_j=2.503, 3.503², 2.503, respectively, average<=2.88. (Words with i first or j last vanish exactly.) Same weighted bit proof in U13 applies, only removes donors. Combining the two drop bounds by component L2 triangle, then six-component square sum, gives factor sqrt6*(4.173+2.88) instead of sqrt24*4.173; J same. Hence previously .254 I drop cost is reduced to <=.215 I.

At literal δ=1/120 total global norm coefficient in units I sqrt Σδ_p² is at most
1.006 + sqrt(.68)*(20.9/120+11.5/120+.023)+.215 < 1.463.
Multiplying I<=1.01 gives <1.478 (<1.5). Squared <2.185 (<2.25). This is a quantitative whole ORIGINAL interpolation curvature bound (accepted literal weighted face proof), not only linear or small-cap asymptotics. The prior pointwise bound sup |F_ij|<1/60 uses only sup λ'<=1.05 and original max δ, unchanged by integrated refinements; thus the accepted exact dilation/Adams actual relative-index identification applies. In original Wilson A=half Σ chord², nonzero fundamental geometric charge implies A>=2π²/(1.478²)>8π²/9, so actual finite-action overlap index is zero throughout the FULL earlier compact subthreshold blow-up range A0<8π²/9. This does not exclude accidental balanced zeros or give their physical smallball; it removes protected index from every subthreshold finite-action profile without cap retune. Peer review of this integrated numerical sharpening requested.


Final review scope: U13 narrow acceptance new §11 near-linear integrated hats and true projection-drop reduction: curvature norm²<2.185 sum chord²; unchanged pointwise cap.
