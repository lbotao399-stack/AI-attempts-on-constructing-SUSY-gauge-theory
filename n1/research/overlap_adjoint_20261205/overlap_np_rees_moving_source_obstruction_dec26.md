# Moving-source first jet and precise obstruction to a full Rees comparison

December 27, 2026. Research only. Selected e=0 all-axis AP SU(2) overlap sector; use pinned Algebra 5d6e73239bb2937d3225e85794f27910c7446791, Cone d62c681a43badce702f3eccd0bf1cf00f0b3b70a, Running witness fc25eb5e0e1942bc56f8295f3e91f6762e24fed1, Matching #949, common normalized current #953, and the same low separated hierarchy. Companion overlap_np_anomaly_fortuities_filtered_complex_dec26.md. Here t_q=g_R²(a_q) denotes the effective weak-scale variable, not the microscopic curvature normalization t^i_N in #949 and not an asserted independent coupling family.

## 1. Finite microscopic source identity and continuum running frame

#949 Eq.(1), for w=3,7/2, defines the reference-to-raw centered stencil map C^i=(t^i_{N_i})^{-n}(h^i_{N_i})^{-k}(M^i_{N_i-1})^{-1}…(M^i_0)^{-1}, with common physical volume factor a^4 outside. The two schemes have exactly the same microscopic centered stencils and common order. U_{d,N}=(C^2)^{-1}C^1 gives O^1(v)=O^2(Uv) on the actual finite insertion. Eq.(5) reflected Gram congruence and fixed-q positivity give U and U^{-1} bounded at the fixed reference coordinates along the selected iterated limit; Eq.(7) matches separated words. This is not an assertion that C_N or U has a weak-coupling Taylor expansion, or that a fixed-reference bound is uniform in a moving UV frame.

For bilinear v_± in the original scheme Running (15) defines G_N=(prod_{j<N}λ_j)^−1 L^{3N} M_0…M_{N−1}, tending to G∞ with O(x_N^−B) tail for every fixed B. Therefore on the original finite such bilinear

  C_N G_N v_± = h_N^−2 L^{3N}/(prod λ_j) v_±

exactly in raw field order. The right side has definite microscopic chirality, no moving mixing. One must use a^4 and all pinned normalization factors when inserting actual stencils. In the common new schedule replace reference source by U_{d,N}G_N v_± before the retained-source prescription on all sublists, as #949 §3 requires. This is a same-insertion identity, not an independent gauge law or direct unproved mixed cutoff prescription. At fixed q cutoff and volume removal transport G_N→G∞ to the actual original target. Centering and odd ordering are already included.

At UV probe radius ρ=a_q=a0 L^-q, Running (14)–(20) gives exact re-expression of the physical reference chiral scalar in its running column:

  ρ³ M_-(h_ρ) = Z_q O^[q]((1+δ_q)v_-;h^(q)),
  Z_q = a0³ β0/(K_q β_q),   δ_q=O(x_q^-B),

where h_ρ=ρ^-4 h(x/ρ), and h^(q)=h(x/a_q) in the native unnormalized profile notation. Fixed h^2 fermion conventions in O^[q] can be retained as part of the free reader. The equality denotes the field with the actual profile and running coordinates, not equality to a free field. Distributional integration by parts yields

  ρ⁴ ∂_e M_-(h_ρ)=Z_q O^[q]((1+δ_q)v_-;(-∂_e h)^(q)).

The derivative profile has the same fixed separated support. Since t_q log(1/ρ)→4π²/3 and β_q/log(1/ρ)→3/π², one gets β_q t_q→4 and Z_q/t_q→z*=a0³ β0/(4K∞)>0. If fixed h^2 factors are moved into Z_q rather than the column, change z* consistently; nonvanishing and the first-jet criterion do not depend on that choice. No assertion of a full Z_q Taylor expansion past this first asymptotic term.

## 2. A verified restricted two-column asymptotic d1

Let h be the fixed narrow positive-time test used to make both free OS forms positive. Fix a dotted label, write J=J_{-dotβ-}, T=∂_{-dotβ}barφ. Algebra explicitly barφ=M_- and q_+J=d_A T, q_+ T=0, d_A=2ra/3 !=0. On selected physical positive-time states set

  X_q=ρ^(7/2) [J(h_ρ)],     Y_q=ρ⁴[T(h_ρ)]/Z_q,
  D_q=√ρ Q_+.

Cone (29),(30) imply D_q X_q=d_A Z_q Y_q exactly and D_q Y_q=0, with all vectors in its domain. X_q and Y_q have nonzero finite UV free reader norms: current limit Algebra(6),(7), derivative Running(19) and the explicit separated reflected derivative kernel; parity distinguishes them. Current phase may vary with q; retain it in the basis or use a subsequence on which the unit phase converges. If a phase rotation is made to align the free current and charge, transform d_A accordingly; its limiting coefficient remains nonzero.

Define R_1 to be sequences along these q with f_q=f0+t_q f1+o(t_q), modulo o(t_q). Since t_q→0 this is canonically C[t]/(t²). Consider the free R_1 module of the two moving field/state columns X,Y with differential determined by the exact sequence action. It is well-defined under this ring quotient since d_A Z_q has first jet d_A z* t_q, and D_qY=0. On this specific module the associated graded has zero d0, and

  d1[X_0]=d_A z* [Y_0] != 0.

This is a verified first asymptotic jet death on an intrinsically constructed *restricted* physical two-column complex; no full lattice/twist power-series expansion was assumed. It is stronger than an unsupported extrapolation from norm order. It is not yet a verified d1 on the full formal perturbative operator complex: additional columns can change the deformation and must intertwine at first order. A field/state Gram at one positive-time profile is not a universal cohomology comparison.

Both leading columns are nonexact even in the full ordinary free polynomial jet complex. Target proof: take two same-color negative-chirality Weyl waves with complex null p_i=(0,1)⊗η_i, η_1=(1,0), η_2=(0,s); all positive chirality and F zero. Each q+ variation vanishes by Physical Charges (3) and native Fierz identity, since the vector (gamma_mu X)_+ of each mode is proportional to p_i. The scalar derivative has nonzero θ_1θ_2 coefficient, and varying s proves arbitrary transverse derivative combination nontrivial. Source proof: take same-color free selfdual curvature f_ab=λ_a λ_b exp(i p x), λ=(0,1), p=λ⊗η, and Xdot=θ η' exp(i p' x), p'=λ⊗η'. Set the opposite curvature and positive Weyl field to zero. Maxwell EOM/Bianchi hold since the selfdual f contraction with raised λ vanishes, and Weyl is on-shell. q+Xβ is proportional to f_{+β}=0; q+F curl from Xdot vanishes as before; q+Xdot=0. Thus evaluation annihilates q+ of every local polynomial in curvature/spinor jets, yet J_{-dotβ-}∼f_{--}Xdotβ evaluates nonzero when η'_dotβ!=0. Consequently the leading two columns give two nonzero free cohomology classes. Free source scalar charge and all wave phases follow the same fixed native frame; gauge-potential or inverse-derivative preimages are not in the local gauge-invariant polynomial complex.

## 3. Regulator diagonal versus UV comparison

For any finite list of separated Gram entries and marked-shell Ward pairings at fixed q, #949 and the common selected iterated convergence let one choose a sufficiently large physical period d(q) then sufficiently fine depth N(q), so every rescaled entry differs from its *physical* selected limit by less than t_q^{m(q)} for any chosen m(q)→∞. Include all explicitly known finite multiplicative running/profile factors when choosing the tolerance. Enlarging the list diagonally covers a countable family of tests. This is an existence statement of a diagonal sequence, not a uniform cutoff rate or practical numerical complexity claim. It shows the formal obstruction is not merely an inability to take a cutoff sufficiently fine at each fixed probe radius. It does not compare the limiting physical Gram or Ward matrix at moving radius to its formal/free expansion; the available RG UV error can be larger than t_q.

## 4. Concrete full-complex comparison obstruction via Gram duals

Let A_0 denote a finite collection of free on-shell local field blocks closed under the relevant nilpotent free supercharge q0, with appropriate distinct engineering dimensions and all null/EOM relations quotiented. For the full problem this must include every field/differential/contact sector intended, not just weight≤4 known singletons. Pick a fixed finite profile family giving a nondegenerate free reflected Gram on these quotient coordinates; more probes can be added. Let E_q map these coordinates to physically normalized continuum local field (or positive-time state) columns, using the actual source maps above, common scheme, and declared phases. As dimension w increases by 1/2 under Q, normalize by ρ^w and use D_q=√ρ Q consistently. Require the columns and charge actions on a common energy core, uniform bounded Gram and inverse on each block. This is an actual new condition for broader weights and higher contact sectors.

Write G_q=E_q†E_q, M_q=E_q† D_q E_q (target and source Gram blocks when dimension differs), and A_q=G_q^−1 M_q. These finite matrices are measured by same-source separated readers, using Ward shells for D_q; no formal expansion built in. Define residual R_q=D_q E_q−E_q A_q; it is orthogonal to the target tested span. The reference matrix F_q between alternative field prescriptions is U transported into the moving frame; its regularity must be assessed, not assumed from bounded U at the fixed reference scale.

A sufficient first-jet theorem is:

(i) A_q=A_0^{diff}+t_q A_1+o(t_q) with A_0^{diff}=q0 on all intended blocks; both limits measured in fixed compatible coordinates. E_q and its inverses on the image remain bounded.
(ii) R_q=o(t_q) and D_q R_q=o(t_q) in state norm (or appropriate families of separated quotient seminorms stable under D_q). Mere norm smallness of R_q is insufficient since Q is unbounded; e.g. energy-bracket control ||√(ρH) R_q||=o(t_q) suffices using Cone (28). On exact closed local component blocks R_q=0; otherwise this is a missing reader and closure supplier.
(iii) E_q has the asserted leading free local map, not only a norm match; the same null representative, derivative and contact prescriptions are used.

Then D_q²=0 yields E_q A_q²=−R_q A_q−D_q R_q=o(t_q). Invertibility of the Gram on the image gives A_q²=o(t_q). Thus q0²=0 and q0A1+A1q0=0. Given the asymptotic chart, [A1] on H(q0) is a well-defined first differential. A regular frame change W_q=W0(1+t_q B+o(t_q)) conjugates A1 up to the exact Hom term [q0,B] (after W0 identification), leaving the induced map on free cohomology invariant. Singular normalization changes do not have this property. Our two-column complex already supplies one exact A1 entry in its own moving frame. A verification of the full extension must test the complementary columns and their leakage, which is not guaranteed by the current anomaly identity or Gram coercivity.

Now compare to a distinct free/twist complex V_B with q_B,0 and independently computed q_B,1, and a leading chain map F0:V_A→V_B intertwining q_A,0 and q_B,0 (classical comparison only). The order-one obstruction to F=F0+tF1 intertwining the two first jets is

  E=F0 A_1−q_B,1 F0,
  δ_Hom F1=q_B,0 F1−F1 q_A,0=E.

Because q_B,0q_B,1+q_B,1q_B,0=0 and q_A,0 A1+A1q_A,0=0, E is a degree-one Hom cocycle. Choose contractions (i_A,p_A,h_A), (i_B,p_B,h_B) with q h+h q=1−ip on the finite free complexes. Then

  δ_Hom(h_B E−i_B p_B E h_A)=E−i_B (p_B E i_A) p_A.

Exact condition: an F1 exists iff p_B E i_A=0. Thus a cohomological projected discrepancy is an actual obstruction; if zero the displayed formula supplies a primitive F1, not an appeal to homotopy by name. If a particular F1 is required to preserve extra geometric/source data, it may face additional constraints beyond this unrestricted Hom condition. Repeat to higher orders with lower-order intertwiner coefficients included in E; need expansions and graph/closure control through that order. No current packet proves (i)–(iii) through t on the complete actual-to-twisted complex.

## 5. A calibrated two-column test for curvature-square κ and flat effects

Use the exact anomaly pair as an internal positive leading-order control on charge normalization. For another physical column O and proposed target derivative D (e.g. curvature-square in #946), independently construct same-trajectory moving source and target charts with nondegenerate Gram, correct engineering scaling, and operator phases. Let ℓ_Y be the dual of its anomaly target chart and ℓ_D the dual of the spin2 target chart. Define

  A_an(q)=ℓ_Y(D_q X_q)=d_A Z_q,
  A_O(q)=ℓ_D(D_q X_O,q),   R(q)=A_O(q)/A_an(q).

Anomaly denominator nonzero and of order t_q, so R is a same-charge normalized operational reader; it cancels a common q scale, not arbitrary independent O or D redefinitions. If #946 exact direction holds in the same physical low extension and no residual leakage, A_O recovers κ times the ratio of actual moving source normalizations. Independent O and D normalization, graph domain and common-source field matching are still required; anomaly does not magically provide them. A nonzero constant R suggests an order-t action; a leading t_q^{n−1} R suggests order-t^n; to declare d_n verify the formal surviving classes and lower-order corrections with the comparison criterion above. A nonzero flat R with bounds O(t_q^m) for every m would give a flat physical action in this pinned normalized reader, but to identify a *genuinely new* beyond-all-orders lift establish survival in the full formal complex and absence of competing lower-order exactness. A flat discrepancy from a one-loop formula with nonzero leading action is instead a correction to an existing lift, and requires a specified reference exact summation to be physically robust.

This separates a concrete verified restricted asymptotic d1, the exact obstruction to extending it, and the independent work required on κ. No equality of the full formal twist and reconstructed physical Hilbert algebra or nonperturbative-flat coefficient is established.
