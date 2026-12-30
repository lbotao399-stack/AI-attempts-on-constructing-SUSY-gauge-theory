# Actual weak compact predictor: strict subcritical action contraction after retaining quartic curvature error

Research-only continuation of the actual b3d4499a and d702fe39 global noise-free weak predictor. Those two exact sources isolate the signed cubic and derive the sharp finite-row smoothed slack comparison without assuming a global sign. Here on a true flat-exterior compact patch, in the strict fundamental half-chord energy range E<π², the signed cubic itself is strictly subcritical and every remaining quartic error is absorbed. This does not assert an all-depth noisy/repaired law or a physical pressure bound. Fix true L,J≥2 before the cap; all constants can depend on the strict energy margin and that fixed pair. Use actual lifted infinite lattice with compact curvature or an injectively embedded compact support with enough flat margin for the finite rows used below. No critical global gauge choice is made. The supports of all used smoothing words and comparison charts are within this true margin; all action outside is flat. Actual paths and frame branches are the ones of those prior sources.

## 1. Exact sharp cubic inequality for fundamental SU2 curvature

For any six imaginary quaternion components B_ij=-B_ji at one root put |B|²=Σ_{i<j}|B_ij|². The signed invariant T=Σ_{i<j,k}<B_ij,[B_ki,B_kj]> obeys

 |T|≤(4/√6)|B|³.                                                (1)

For each unordered triple of axes its three oriented contributions have the same absolutely bounded scalar triple product by Lie invariance; quaternion bracket has size at most twice the product, hence absolute sum ≤6 times the product of the three corresponding edge norms. Across the four triangles of K4, group the six edge magnitudes into their three opposite-edge pairs, vectors x,y,z∈R²_+. The triangle sum is a parity trilinear form: after labeling each pair, sum four products selecting one member from each, with parity fixed. For fixed x,y, the two coefficients of z have size at most ||x||||y|| by Cauchy (the two possible permuted pairings of x,y). Thus the triangle sum ≤√2||x||||y||||z||≤√2 (|B|²/3)^(3/2). Multiplying by six gives (1), including zeros. This is in the fundamental half-chord convention, not the adjoint rescaled version.

Use the exact discrete dual potential inequality f7e0419 for compact supported scalar fields on the native lattice:
 Σ V |v|²≤ (C_S||V||₂+c_*||V||∞) Σ |∇v|²,
 C_S=3/(4π√6), c_* fixed finite.
Apply it with v=|B| and V=|B|. Actual unitary covariant transport gives the true diamagnetic |∇ |B||²≤G² pointwise on each edge. Therefore
 Σ |B|³ ≤(C_S√E+c_*√6 δ) G²,
 |2 Σ T(B)|≤(√E/π+Cδ) G²,                                     (2)
because 8/√6·C_S=1/π exactly. This uses the true compact flat exterior, no asymptotic continuum Sobolev constant inserted for arbitrary lattice spikes. It also implies the quartic curvature control, writing Q=Σ_p |B_p|⁴≤Σ_x |B(x)|⁴,
 Q≤√6 δ Σ |B|³≤C(E_*) δ G²                                   (3)
when E≤E_*<π². Its role is to absorb the genuine local product errors, not to strengthen pointwise cap.

## 2. Refining b3d's true local errors to Q rather than δ²E

The error bounds in b3d can retain local curvature products before using a global sup. All determining stencils here are fixed size. Let b_loc be the Euclidean norm of all actual B in a fixed enlarged chart and g_loc the actual neighbor difference norm; bounded overlap yields Σ b_loc⁴≤C Q, Σg_loc²≤C G². This holds also for finite sums of shifted local charts (fixed multiplicity). For the rectangle logs versus half-chords, the cubic remainder in a face is bounded by C|B_p|³; finite product log errors after degree2 have size O(b_loc³), so after contraction with linear row O(b_loc) their summed action error is O(Q). The cubic pair term orthogonal to the common average is still paid by Cδ times the positive rectangle variance, as in b3d (1). For actual transport comparisons and normalized first-frame versus chosen root-path comparisons, before taking any global cap, the error on a given B row is bounded C b_loc |B_p|: the finite path swaps or genuine local frame branch yield error O(b_loc) on transports. Their ℓ² errors are therefore O(√Q), not merely δ√E. The coherent holonomy C(d) minus its linear transported sum X(d) and identity likewise has local bound C b_loc², so its squared total comparison error is O(Q). In b3d's slack gradient proof, replace every δ times local row by this product bound; in-plane and transverse selected positive row estimates and finite incidence are unchanged. Consequently
   G² ≤ C(S+Q).                                                 (4)

In the local affine comparison for D_y,ij's cubic, its two-chart difference is bounded by C(g_loc+b_loc²), since each actual log/curvature comparison error is quadratic in local curvature before capping. (This is the same finite sorting and same root tree linear affine identity, not an approximation of arbitrary absolute gauge potential.) The cubic Lipschitz bound is C b_loc² times that difference, and its higher Taylor errors O(b_loc⁴). Summing yields C√Q G+C Q. The replacement of coarse-root T by fine-cell T has the same bound by true invariant transport and cubic Lipschitz. Fine chord/half-chord difference sums O(Q). Thus exact b3d (4) refines to
 S_f−S_c = S + 2σ_w² Σ T(B) + R,
 |R|≤C δ S+C √Q G+C Q.                                         (5)
Every actual error class is kept: rectangle product cubic variance, integer path and frame differences, unknown higher mean jets, affine comparison and coarse-root counting. No additional cancellation or assumption about these errors is made.

## 3. Refining d702's sharp smoothed comparison on these actual curvature inputs

Fix a smoothing radius r0 before δ. It will depend only on the fixed L,J and strict margin. The finite scalar Laurent row A, contraction C, zero value/first-jet factorization and weights d_{ij,k} of d702 are unchanged. All covariantized operations in that proof act on f (actual root-transported B), its finite residue average/difference, or finite actual transport averages of those arrays. For these particular inputs every path-composition error that was bounded by C_{r0} δ√E is in fact bounded C_{r0} √Q: a path swap difference has coefficient at most C times the sum of real plaquette chords in its fixed determining patch, multiplied by a finite linear combination of actual transported B. Its ℓ² product is bounded by the product of the two ℓ⁴ norms. Each actual finite path row and curvature sum has bounded ℓ⁴ norm by its fixed finite incidence and coefficients (unitary transports), hence by C_{r0} Q^1/4; the product gives √Q. This is only a source-specific bound on these actual curvature arrays, not an operator improvement for arbitrary input vectors. It applies equally to coarse rectangle path swaps, moving one smoothing through another, row factorizations and residue root comparisons. Coherent variance comparison and cell Poincare errors were already refined in §2. One-direction smoothing telescoping is exact and needs no error change.

Accordingly the exact proof of d702 (2) gives for b_s=P_{r0}b as there
 ||Y_U b_s||≤√S+C(1+r0)^−1 G+C_{r0}√Q.
Use (4), choose r0 large enough for any fixed ε>0 and use Young, obtaining the sharp receiver
 L² Σ_{y,ij,k} d_{ij,k}|(S'_k−I)b_s,ij|²
      ≤(1+ε) S+C_ε Q.                                          (6)
All constants are finite at this chosen r0; no limit of r0 with δ is necessary.

The cubic of the smoothed coarse array differs from that of the fine actual B by the same Lipschitz estimate
 |L⁴ Σ_y T(b_s)−Σ_x T(B)| ≤ C_{r0}(√Q G+Q).                    (7)
Indeed compare root-transported cell residue to its average and the latter to its finite root-smoothed b_s; their local difference has squared norm ≤C_{r0}(G²+Q), by finite path steps and the same product errors. The cubic Lipschitz coefficient is the square of local curvature norm, bounded after summing by C_{r0}√Q. Also all these transports preserve the ℓ⁴ bound. Equation (7) needs no operator Hodge cubic substitution; it is the true local same-root invariant transfer.

## 4. Strict subcritical absorption and deterministic exact sign

Put B̃(y)=L² b_s(y), a genuine transported 2-form array on the coarse root lattice, not claimed to be the actual coarse curvature. The literal normalized residue average and positive covariant smoothing give
 Σ_y |B̃|² ≤ E,   ||B̃||∞≤C_Lδ
 by Jensen/contractivity in counting: b has squared norm≤L^-4 E and smoothing contraction. It is compact supported, since actual curvature vanishes outside the true enlarged compact patch and the smoothing has fixed finite range, and all norms can be read on its actual compact lift. Apply (1),(2), with the exact same sharp discrete scalar potential inequality on that coarse lattice, and its true straight coarse root unitary shifts. It gives
 |2 L⁴ Σ_y T(b_s)| = L^-2 |2 Σ_y T(B̃)|
   ≤ (√E/π+C_L δ) L² Σ_{y,ij,k}|(S'_k−I)b_s,ij|².              (8)
The factor L^-2 is precisely degree3 scaling L^6 relative to L⁴. Thus the factor multiplying the coarse unweighted gradient is subcritical if E≤E_*<π², without any use of the presumed sign of the charge.

Fix k0 with √E_*/π<k0<1. For sufficiently small δ the coefficient in (8)≤k0. As d_{ij,k}≥σ_w², combine (6),(7),(8):
 2σ_w² Σ_x T(B) ≥ −k0(1+ε) S−C_ε Q−C_ε√Q G.
Choose ε fixed small enough that k0(1+ε)<1. Insert into (5) and let c0=1−k0(1+ε)>0:
 S_f−S_c ≥ (c0−Cδ) S−C_ε(√Q G+Q).

By (3),(4), Q≤Cδ(S+Q), hence Q≤C'δ S for all sufficiently small δ and G²≤C'S. Thus the final error is at most C_ε(√δ+δ) S, which is absorbed for smaller cap. We obtain the genuine deterministic exact global sign with retained positive slack

 S_f−S_c ≥ c S ≥ 0,      E≤E_*<π²,                             (9)

where c>0 depends on L,J,E_* and δ is sufficiently small after those choices. The estimates actually show dissipation of the covariant gradient through (4). This is a strict low total-action *compact weak* receiver, not a universal global contraction: unbounded-extent or high-action fields need not have the sharp cubic margin, and the exact local cubic obstruction4b68 remains valid without the complete global sum and compact Sobolev absorption.

For the actual lattice trajectory, (9) could pay noise-free successive weak compact owners without an accumulated relative cap loss provided their true enlarged compact domains and subcritical energies persist. It does not pay coupling to an arbitrary nonflat exterior, active repair, radial noise, charge ancestry or a local conditional normalized source; those require actual further receipts. No score claim.
