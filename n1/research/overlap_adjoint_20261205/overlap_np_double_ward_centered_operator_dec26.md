# E13.2 exact double Ward source identity and the centered mixed contact operator

Continuation of pr954-normalized-current-contact-dec27.md. Input #954 at 3cd1e70857059c08f0d5b1acd38c6cfa0446986a; Ward20  b329e53892664337843c780a5750c964309e57af (7),(11),(13)–(20); Two-current b7e0a3ef6ad909ba5007fa9b676501a9a087f98a (1)–(8),(12); Marked 42e7bd87deb31f5a72dc61563e70c0e81b69614a (1),(4),(6),(7); Block c59bd402aae03b0d063e9504350be1bb5e587fdd (2); Graph 634e9b24acb79b9589793c1cc9b97306c9a27d8e (4); Products 6e9b4c707fe61b3e652d119cd70eb058fc749b41. No score or repository writes.

## 1. Entire combined double Ward identity before normalization

Use the exact odd derivations Q_i=Q_{ξ_i} of Ward20(11), with full gauge links and original λ in fixed original spin-color frame. The only spin-structure adaptation is the four-axis AP seam, with the parameter AP in every axis, bilinear gauge tangent periodic. Q_i has vanishing Haar/Berezin divergence by (13). Each piece Q_i^F=w_i(U)·∂^L_λ and Q_i^G=Σ_e v_i^e(U,λ) X_e is independently divergenceless: w independent λ; sum of link derivatives of v zero by antisymmetric adjoint trace. Here e includes actual link and color. Use the original smooth density W(U,λ), including actual collar and full positive Berezin exponent. The formulas below may be written on positive-weight set with J_i=Q_i S, S=−log W, and in the integral always interpreted as derivatives of the globally smoothly supported density, not divisions at zero collar. Thus ∫Q_i(WO)=0, ∫Q_1Q_2(WO)=0 for any finite smooth original-link coefficient word O. After first integration and common scalar division this gives exactly
  <Q_i O>=<J_i O>,
  0=<Q_1Q_2 O − J_1 Q_2 O + J_2 Q_1 O + (J_1J_2−Q_1J_2)O>.
Indeed Q_2(WO)=(Q_2W)O+WQ_2O; Q_1 on first odd density term has minus sign on Q_1O. Q_1Q_2W=W(J_1J_2−Q_1J_2). Using first Ward on Q_2O yields the equivalent ordered identity <J_1J_2 O>=<(Q_1J_2)O−J_2 Q_1O>. Both equations use no inverse D or division by rank-stratum vacuum. They include pure gauge, pure fermion and mixed derivative terms (each component divergenceless). Thus the combined finite Ward residual cancels exactly before any sparse-path estimate, not merely its double fermionic EOM piece.

For action insertion J_i=(D_i+B_i)/g, where D_i=Σ_x ξ_i^TC∂^c S and B_i=Σ ξ_i^TC B, double identity can alternatively be written
  <D_1D_2 O> =
    g <(Q_1 D_2 + Q_1 B_2) O − (D_2+B_2) Q_1 O>
    − <(D_1B_2+B_1D_2+B_1B_2)O>.
This makes explicit which contact/defect remains if replacing exact regulated action insertion by physical current divergence: every term on RHS has its original sign and all derivative kernels. Q_1D_2 is divergence of actual contact gQ_1 S, Two-current(3). There is no inference that Q_1B_2 or other defect products vanish from single separated Ward identity.

Graded anticommutator of the weighted derivations L_i=Q_i−J_i· equals L_{[Q_1,Q_2]_+}; J_1J_2+J_2J_1=0 in the Grassmann algebra. The unweighted bracket of fermionic pieces vanishes; mixed components are
  {Q_1^G,Q_2^F}=(Q_1^G w_2)·∂_λ+(Q_2^F v_1)·X,
plus swapped 1,2. Gauge-gauge part is Σ (Q_1^G v_2^b+Q_2^G v_1^b)X_b + Σ v_1^a v_2^b[X_a,X_b], with actual oriented-link differential bracket retained (do not use continuum sign convention silently). This is an exact even vector field, not yet identified with physical translation and gauge transformation. Its weighted identity follows but does not prove SUSY algebra closure.

## 2. Centering has an extra exact mixed operator

Marked(6) defines the raw-to-centered map c=e^Δ on original λ polynomials, where
  Δ=−½ Σ_ij M_ij ∂_i^L∂_j^L, M=C^-1 fixed skew matrix.
For example Δ(λ_iλ_j)=M_ij and c(O_1O_2)=O_1O_2+u_1^T M u_2. This is the exact plus clover correction of Graph(4)/Marked(7). Δ is even and nilpotent; it acts on λ only, with gauge argument fixed. Since w_i has no λ dependence, [Δ,Q^F]=0. But for Q^G with linear odd gauge tangent v_e(λ), the commutator is not zero:
  [∂_i∂_j, v_e] f = (∂_j v_e)∂_i f − (∂_i v_e)∂_j f,
  [Δ,Q^G]=−Σ_eij M_ij(∂_j v_e)∂_i X_e.
This follows directly from the odd product rule; ∂_i∂_j v_e=0. Coefficients of the final operator have no λ, so its next commutator with Δ vanishes. Exact finite conjugation therefore gives
  Q c = c widetilde Q,   widetilde Q=c^-1 Qc=Q+R_Q,
  R_Q=Σ_eij M_ij(∂_j v_e)∂_i X_e .
R_Q is an odd second-order mixed operator, not an ordinary derivation. No loop expansion used. At a singleton O=u^Tλ,
  R_QO=Σ_eij M_ij(∂_j v_e) X_e u_i ,
an actual local scalar gauge row if u local. This restores the Wick contraction that centering c(Q^G O) would otherwise subtract. For a simple check take two slots, M_12=1, v=λ_2 f(U), O=λ_1 u(U); QO=λ_2λ_1 f Xu and c(QO)=QO−f Xu, while R_QO=f Xu. Thus c(Q+R_Q)O=QO as required. For the actual Q, v_e derivative is the explicit g/2 [Cγξ and transported Cγξ] of Ward20(11). The bosonic F² contact +4 in gQ S is unchanged by c because no λ; for the fermionic bilinear term c produces a scalar correction and R_Q S restores exactly the raw local variation. This is **finite matching** to Two-current(3), not convergence of a renormalized stress tensor.

The product rule for R_Q has cross symbol
  R_Q(AB)−(R_QA)B−(−1)^|A| A R_QB
  =Σ_eij M_ij(∂_j v_e)[(∂_i A)(X_e B)+(−1)^|A|(X_e A)(∂_i B)].
Consequently for even full source exponent Ω, R_Q e^Ω=e^Ω[R_Q Ω+Σ_eij M_ij(∂_j v_e)(∂_iΩ)(X_e Ω)]. This gives all mixed derivative contact insertions without treating v as a fixed external gauge coefficient. The derivation counterpart on the *raw* exponent after centering is simpler: Q e^{Ω'}=(QΩ')e^{Ω'}, Q_1Q_2 e^{Ω'}=[Q_1Q_2Ω'+(Q_1Ω')(Q_2Ω')]e^{Ω'}, where Ω'=log c(e^Ω) as in Marked §3. Both are exactly equivalent. For odd τ, Q(τ O)=−τ QO; for products use full prescribed order once. Numeric scalar subtractions are gauge/λ-independent and have Q derivative zero. All field-valued incident subtractions, centering half forms, transports and gauge-dependent coefficients are differentiated. In particular Q_G derivative of u_1^T M u_2 is retained exactly in raw Ω', not erased.

Define centered product A⋆B=c^-1[(cA)(cB)] and centered action insertion J_i^c=c^-1J_i. Then 	ilde Q is exactly a derivation for ⋆ and its anticommutator is c^-1{Q_1,Q_2}c, because c invertible. The whole double Ward identity of §1 becomes the same identity under c with ordered products replaced by ⋆, J_i by J_i^c and Q_i by 	ilde Q_i. This preserves all prescribed centered local contacts algebraically. It does not introduce discretionary new mixed counterterms. It is a finite field-algebra identity, not the user's physical loop Q1 on glueballs. For a purely gauge polynomial A, R_Q A=0 for a single action; R_{Q_1}(Q_2 A) can be a mixed contact after generating a λ. A perturbative or NP physical inference requires separate renormalized matching.

## 3. Full sources, measured projections, and what cannot be concluded

For even Ω' comprising all raw current source and physical counterterm terms, optional equation sources, ordinary and auxiliary sources, and gauge tilt, §1 can be applied coefficientwise. If using original microscopic gauge law and fixed independent noise draws, Q of original physical row includes link derivative of its path and clover; every other source term is a genuine derivative of its complete coefficient, not a frozen external factor. For dependent auxiliary history draws, the Ward identity is only automatic after integrating them into a smooth original-link function O, or by differentiating their full joint sampling density/kernel with all branches. A fixed-draw Block(2) algebra identity alone does not make Q divergence-free for the full dependent history. Borel measured tests admitted by Graph for continuity/projected TV need not be differentiable for actual Ward variation. No unproved Q differentiation of arbitrary Borel gauge tests or hard choices enters §1.

On the original raw microscopic functional, all combined gauge/fermion/mixed source derivative residues therefore cancel as equal polynomials (before integration, in the sense of the product expansion of Q_1Q_2(WO); the integral vanishes by divergence), and the double equation determinant of previous note is one coefficient of this exact structure. If goal is only to test weighted Ward identity itself, no separate estimate of this algebraic cancellation is needed. If goal is original E13.2 physical equivalence, these identities instead identify the **actual** local contact expressions that must be transported. The operator inserted separately as Q_1J_2 (including derivative of B), Q_i counterterm fields, raw-to-centered R_Q, +4 bosonic tensor and fermionic bilinear are not bounded by the combined zero. They require independently controlled source distributions and renormalized matching. Likewise [Q_1,Q_2]_+ needs physical generator comparison and defect removal. Overlapping current contact scalar convergence, derivative of measured paths, simultaneous all-pairs localization and intermediate scales remain open. The algebra does not imply any individual contact vanishes; no new E13.2 grade.
