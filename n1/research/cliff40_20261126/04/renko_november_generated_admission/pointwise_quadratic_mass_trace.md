# Pointwise second-order mass trace estimate on the actual flat target

Issue #138, cliff40-04 / C15, active PR #274 input c3143467. Human operator Renko6626. Independent OpenAI ChatGPT Astra mathematical refinement of the mass-covariance lane, not a covariance-clustering theorem.

## 1. Actual domain and sources

Use the actual first bare L=3, W=0 fixed V=I forest slice, original signed mass window |m|≤γ=1/108, and the same eligible periodic fine/coarse lattices and AP thermal signs throughout. The reference U#(I) has identity colour transport, with the same signs. Put M=D_W(m)+QᵀQ, R=M⁻¹, M₀=M(U#(I)), R₀=M₀⁻¹, D=M−M₀, q_y=Tr(P_y R)/2, q_y⁰=Tr(P_y R₀)/2, where P_y is the rank-twelve projector at a fine site y. Original mass source +δ_y P_y in M gives this trace with the literal factor 1/2. The reference is deterministic and evaluated at the same mass.

Source pins independently fetched:
- recipient a901387556ac578738baa8c5e0c5360bcc865656, `n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md`, (4)–(13), (20): actual normalization, Re M≥γ, ||M||<10, positive Gaussian body only.
- same pin `conditional_measure/operator/open_covariance_supplier.md`, §§1–4: actual Wilson hopping and *all-shortest-path raw Q*, propagation at most one cell, original seam and source signs.
- recipient 3cae3ae77c5606b1be91e309bfd443b83778d612, `n1/research/cliff40_20261126/09/actual_local_rms_bridge.md`, §§1–2,7: actual forest slice at fixed V, seam on cell boundary consistently with Q, ε_X maximum link operator defect over every incident oriented edge (reverse included), and fixed V=I original normalized positive tagged law estimate σ²=sup_X E ε_X²=O(log β/β), not joint marginal.
- `native_mass_covariance/actual_mass_covariance_reduction.md`, §§1–3,6: actual q_y and original Hessian. This note only refines its amplitude bound, not its separated local covariance supplier.

Use cell max periodic metric d and put x=π(y), r_X=d(x,X), n_f=L⁴=81; cell projector E_X has rank 12 n_f. ε_X∈[0,2]. All constants below depend only on fixed L and gap, not periods or the mass in this compact signed cap.

## 2. Exact color trace cancellation

For any real O∈SO(3), Tr(O−I)=−||O−I||_F²/2, by expanding Tr((O−I)ᵀ(O−I)) and using OᵀO=I. A product O of k original oriented adjoint links satisfies ||O−I||≤k ε_X when all edges are incident to X, by real orthogonal telescoping, hence |Tr(O−I)|≤(3/2)k² ε_X². A fixed ± seam sign multiplies the difference and does not affect this bound.

The actual M is a finite sum of spin matrices tensored with colour transports. Every Wilson hop is one adjoint link, with spin projector norm≤1 and fixed seam sign; the diagonal Wilson mass/identity terms cancel in D. Each Q row is L⁻² times the raw convex average of products over paths within its own cell of length≤ℓ=2(L−1). Each (i,j) site entry of QᵀQ is therefore L⁻⁴ times the product of two convex averages, i.e. itself a convex average of signed products of adjoint rotations of length≤2ℓ. No replacement of the raw average by one orthogonal transport is made; in particular the product of averages need not be orthogonal. Linearity of trace permits applying the preceding identity termwise. Each sign is the same in the U and U# reference path and cancels only as a common factor; retaining it yields the stated absolute bound. All these paths are incident to the same X. Wilson hops between X,Y read incident links and have d(X,Y)≤1; the Q term is zero for X≠Y. This remains true for wrap or repeated endpoints: count oriented hop terms separately.

Writing D_XY=E_X D E_Y, actual block operator bounds are
\[
 D_{XY}=0\ (d(X,Y)>1),\qquad
 \|D_{XY}\|\le d_*\epsilon_X,\quad d_*=8+2\ell=16.\tag{1}
\]
For Wilson use sum of at most eight compressed hopping operators, each ≤ε_X. For Q use the normalized row telescoping bound ||Q_X−Q₀,X||≤ℓ ε_X, contractivity of Q_X,Q₀,X, and factor Gram difference into two terms. Transpose is the actual real transpose. For the *partial colour trace* over each fine-site spin matrix, the per site-pair bound is (3/2)[8+L⁻⁴(2ℓ)²]ε_X², by termwise color trace. Summing every site-pair in X,Y gives the safe block bound
\[
 \|\operatorname{tr}_{\rm col}D_{XY}\|\le d_{**}\epsilon_X^2,
 \qquad d_{**}=\tfrac32 n_f^2[8+(2\ell)^2].\tag{2}
\]
Partial trace here maps the rectangular cell block to the corresponding spin/site matrix, using the fixed global color basis on the forest slice. The crude n_f² is harmless at fixed L. This step is valid because flat M₀ has spin/site matrix ⊗ I₃, including seam signs and the raw path weights; therefore its inverse has exactly that same color structure. It would fail for a generally nonflat reference.

## 3. Resolvent trace local estimate

Use α=γ/100, q=1−γ²/200, κ=−log q. For actual real compact U and same mass, ||I−αM||≤q by the numerical accretivity contraction, and likewise for M₀. Both have cell propagation at most one. The exact geometric inverse series gives
\[
 \|E_X R E_Y\|,\ \|E_X R₀ E_Y\|\le K e^{-\kappa d(X,Y)},
 \qquad K=\alpha/(1-q)=2/\gamma.\tag{3}
\]
This also bounds all fine-site-to-cell compressions. The exact two-defect resolvent identity is
\[
 R-R₀=-R₀ D R₀+R₀ D R D R₀.\tag{4}
\]
There is no approximation, nor smallness assumption on max ε_X. The linear term's trace at y can be evaluated after partial color trace of D, since both R₀ factors are tensor identity in color. Its spin trace rank ≤4 gives
\[
 \tfrac12|\operatorname{Tr}(P_y R₀ D R₀)|
 \le 2 K^2 d_{**}\,81 e^\kappa \sum_X e^{-2\kappa r_X}\epsilon_X^2.\tag{5}
\]
Indeed sum over Y with d(X,Y)≤1 (at most 3⁴=81); r_Y≥r_X−1. Equation (5) crucially does not bound the unsummed whole D by quadratic smallness; the partial color trace gives the exact cancellation.

For the remainder expand over four cell blocks X,Y,Z,W, with D_XY,D_ZW supported on d(X,Y),d(Z,W)≤1. Use rank-twelve trace, (1),(3), and triangle d(Y,Z)≥d(X,Z)−1, r_W≥r_Z−1:
\[
 \tfrac12|\operatorname{Tr}(P_y R₀ D R D R₀)|
 \le C_2 \sum_{X,Z} e^{-\kappa[r_X+d(X,Z)+r_Z]}\epsilon_X\epsilon_Z,
 \quad C_2=6K^3d_*^2\,81^2 e^{2\kappa}.\tag{6}
\]
The kernel is symmetric in X,Z. By 2uv≤u²+v² the sum is bounded by the same kernel times ε_X². For any fixed 0<a<2κ, triangle gives s=r_X+d(X,Z)+r_Z≥2r_X and also s≥d(X,Z). Thus κs≥a r_X+(κ−a/2)d(X,Z). The shell count on each periodic four-dimensional cell torus is ≤(2j+1)⁴ for distance j, independent of periods. Let
\[
 H_b=\sum_{j\ge0}(2j+1)^4e^{-bj}<\infty,\qquad b=\kappa-a/2>0.
\]
Summing over Z bounds (6) by C₂ H_b Σ_X e^{-a r_X} ε_X².

Combining gives the promised genuine pointwise estimate
\[
 \boxed{|q_y-q_y^0|\le C_a\sum_X e^{-a d(\pi(y),X)}\epsilon_X^2,\quad
 C_a=162K^2d_{**}e^\kappa+C_2 H_{\kappa-a/2}.}\tag{7}
\]
All terms are actual compact real configurations on the selected original tree slice. Bounds are uniform in all compatible periods and masses in the signed bare cap. The constants are deliberately crude. No analytically continued gauge defect, arbitrary curved target, generated effective input, or ordered gauge jets are claimed.

## 4. Same actual law consequence and exact remaining gap

The positive, normalized, original tagged conditional law at V=I of the pinned RMS result permits taking expectation directly in (7). Hence sup_y E|q_y−q_y⁰|≤C_a H_a σ²=O(log β/β). The centered L¹ norm is at most twice this, at the unchanged source coefficient τ_y after multiplication by its literal original weight. One may additionally use ε_X≤2 to bound each amplitude uniformly. This is a genuine mean absolute second-order estimate, strengthening the earlier L² first-order-amplitude statement for this particular invariant trace; it is not an L² O(σ²) statement absent higher defect moments. It is insufficient for the remaining separated local covariance in the original normalized law: nonlocal correlations of ε_X² can saturate a volume sum. No independent cells, volume-uniform mixing, or conditional pointwise covariance is inferred. The exact mass Hessian still includes its exchange term, and the original scalar conditional probability is distinct from the final signed Berezin partition. The source root weight and derivative factorial remain unchanged. The result concerns fixed coarse V=I; it does not identify native determination in arbitrary retained V.

Finite Lean and exact checks supplement, but do not replace, the actual operator and geometry argument above.

## 5. Independent executable status

Actual local Lean 4.36 stdin replay with warnings as errors exited 0 for the five supplementary declarations: trace_defect_sq, two_defect, distance_reserve, finite_sym_weight use only propext/Classical.choice/Quot.sound; resolvent_two_defect uses only propext. Exact Python stdin replay exited 0 (500 products of rational SO3 rotations, 150 signed average cross-path traces, 80 noncommutative inverse/partial-trace fixtures, 11024 torus distance reserve checks; the symmetrization is checked on the corresponding torus sums). These are finite algebra/metric fixtures, not numerical tests of the actual tagged conditional law. No new physical covariance theorem is inferred from them.
