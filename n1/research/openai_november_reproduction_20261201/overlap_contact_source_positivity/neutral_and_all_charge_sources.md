# Positive scalar coefficient domination of actual neutral overlap sources

An actual finite-cutoff reduction for the neutral, contact-subtracted physical source hierarchy. It is independent of and strengthens the onsite coefficient positivity result. It does not supply the remaining quantitative C14 susceptibility scaling or an arbitrary charged/topological source bound.

Let \(V_\pm\) be chirality-homogeneous coordinate subspaces spanned by complete local Kramers pairs, e.g. all physical spin pairs of each chirality at two specified finite physical supports. If colors are all included the projections are gauge equivariant. For the genuine auxiliary contact-subtracted field \(\psi\), define the raw positive scalar activity coefficient
\[
 M_r(U)=[b_+^r b_-^r]\,G_U(0,b_+P_++b_-P_-).
\]
It is defined without dividing by the original field Pfaffian and is nonnegative at every admitted field by coefficientwise positivity. Let \(\mathcal R_k(U)\) be any actual raw ordered \(2k\)-row insertion in \(\psi\) with \(k\) rows from \(V_+\) and \(k\) from \(V_-\). Normalize each row by its Euclidean coefficient norm and denote the product of these norms by \(J\); rows may be gauge dependent. Then on every admitted field
\[
  |\mathcal R_{2r}(U)|\le J M_r(U),\qquad
  |\mathcal R_{2r+1}(U)|\le J\sqrt{M_r(U)M_{r+1}(U)}.
\]
The subscript is the number of rows of each chirality, not the total source degree. All assertions apply to the original AP measure, with contact restored by its specified invertible polynomial. A close pair of original source locations must not silently be evaluated in the contact-subtracted variable.

**Proof on invertible fields.** Put \(X=D^{-1}-I\). It is anti-Hermitian, chirality odd and quaternionic. In \(V_+\oplus V_-\), its blocks are \(0,A;-A^\dagger,0\). The signed fixed \(C^{-1}\) on the source coordinates is unitary and commutes with the selection of chirality subspaces; it changes neither the singular values nor Euclidean row norms. The quaternionic singular values of \(A\) are \(s_1\ge s_2\ge\dots\), each repeated twice in its complexification, with harmless zero padding. For the scalar probe, the determinant lemma reduces exactly to
\[
 G_U(0,b_+P_++b_-P_-)=\mathrm{Pf}(CD)\prod_j (1+b_+b_-s_j^2).
\]
Indeed the determinant is the square of the right-hand product after vacuum normalization, and the positive constant coefficient fixes the polynomial root. Therefore \(M_r=\mathrm{Pf}(CD)e_r(s_j^2)\). The neutral Wick Pfaffian reduces to the determinant of its opposite-chirality pairings, up to a single ordered convention sign, since both diagonal blocks vanish. Its modulus is bounded by \(\mathrm{Pf}(CD)J\|\wedge^k A\|\). For even \(k=2r\), this norm is at most \(\prod_{j\le r}s_j^2\le e_r(s_j^2)\). For odd \(k=2r+1\), it is at most \(\prod_{j\le r}s_j^2\,s_{r+1}\le\sqrt{e_r(s_j^2)e_{r+1}(s_j^2)}\). The argument retains the actual charge and all oriented coordinate rows.

**Singular fields.** If the index is nonzero, the exact contact-subtracted axial charge law at that field forces every neutral \(\mathcal R_k\) to vanish, so the inequality follows from positivity of \(M_r\) alone. If the index is zero, the zero-mode spaces in the two chiralities have equal complex dimensions and are quaternionic. Use a quaternionic unitary to identify them and let \(K=\begin{psmallmatrix}0&I\\-I&0\end{psmallmatrix}\) there, anticommuting with chirality. On that finite kernel subspace replace the unitary \(V=2D-I=-I\) by \(-e^{\epsilon K}\), leaving its reducing orthogonal complement unchanged. This is solely an algebraic continuation of the proof, not a perturbation of the physical gauge law or a dropped index component. It preserves the donor quaternionic reality, \(V^\dagger=\mathrm{chir}\,V\,\mathrm{chir}\), hence GW and \(D^TC=CD\), and yields invertible \(D_\epsilon\) for small nonzero \(\epsilon\). The same Pfaffian orientation holds, by the massive homotopy to \(I\). Both raw polynomials \(\mathcal R_k\) and \(M_r\) are continuous in the full finite skew matrix, so the nonnegative comparison extends through zero weights, including saturated balanced quartets.

**Integrated consequence and exact scope.** The actual gauge weight on the full collar is nonnegative. Integrating the first inequality and applying scalar Cauchy–Schwarz to the second gives the original normalized physical bound (for constant deterministic row-norm envelopes \(J\))
\[
 \frac{|\int\mathcal R_{2r} \,d\mu_g|}{Z_N(0)}
   \le J\frac{\int M_r\,d\mu_g}{Z_N(0)},\qquad
 \frac{|\int\mathcal R_{2r+1}\,d\mu_g|}{Z_N(0)}
   \le J\sqrt{\frac{\int M_r\,d\mu_g}{Z_N(0)}
                    \frac{\int M_{r+1}\,d\mu_g}{Z_N(0)}} .
\]
The comparison keeps the actual compact physical normalization and uses genuine nonnegative local scalar coefficients, not a separate cut, massive propagator, or product of approximated sectors. It reduces a neutral source control problem to an integrated positive localized mass susceptibility hierarchy. If one substitutes the measured global physical mass polynomial, elementary coefficientwise order bounds its local activities, but a bound good enough at physical resolution remains required. Charged \(k_+-k_-\ne0\) source words, non-source Ward defects, and contributions of original contact restoration require separate care. No score changes.


Independent audit accepts both inequalities and the donor-compatible balanced singular continuation. At nonzero index there is a stronger exact fact: both \(\mathcal R_k\) and \(M_r\) vanish separately. The saturation proof supplies the stronger continuous charge assertion: every zero mode uses a source row of its own chirality, and all remaining contact-subtracted nonzero-mode contractions pair opposite chiralities. If the zero-mode counts in two chiralities differ, a balanced source has no nonzero contraction. This is not an inference from quarter-turn symmetry alone.

The argument also works with a field-dependent orthogonal projector commuting with chirality and the physical quaternionic antiunitary. Choose an adapted orthonormal quaternionic basis in each chirality rather than insisting on real literal coordinates; the skew charge is then the same fixed unitary symplectic block, and the complex row norms and Gram determinants are unchanged. In particular apply the exact transport \(F=b^{-1/2}F_b Q_b\) of [the existing massless source comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f5a70c8095f2c7d8b055e1ace2926872500021e4/n1/research/overlap_adjoint_20261205/physical_source_pfaffian_bound.md) where \(Q_b\) is the actual compatible coisometry. For a neutral \(2k\)-row block test the factor \(b^{-k}\) is exactly supplied by the degree of the localized positive activity coefficient at \(b^{-1}(P_++P_-)\). The resulting sufficient scalar is a genuine contact-subtracted balanced coefficient \(\int b^{-2r}M_r/Z_N(0)\), or the adjacent geometric mean, rather than the whole ordinary positive mass-update partition. This is a smaller, degree-resolved source test with the same actual normalized scale. It still needs bound across the critical sequence; the cited full source proof separately handles unbalanced/charged terms that cannot be silently omitted.


## An all-charge contact-subtracted comparison

There is also a less degree-specific bound covering every actual ordered \(\psi\) source, including the genuinely charged \(\nu=\pm4,\pm8,\ldots\) saturation strata. Let \(F=FP\) consist of \(2k\) such rows, with an adapted compatible projector \(P\). At \(m>0\) compress \(X_m\) to \(P\); let \(X'_m C_P^{-1}\) denote the normalized source skew covariance in a symplectic-frame basis. Its paired singular values are \(s_1,s_1,\ldots,s_d,s_d\), the same as those of \(X'_m\). The full squared sum of its coordinate source Pfaffian coefficients weighted by \(t^{|J|}\) is \(\prod_i(1+t^2s_i^2)=\sqrt{\det(I+t^2 X_m'{}^\dagger X'_m)}\), using unitary skew normal form of the source covariance. Accretivity implies
\[
 (I+tX'_m)^\dagger(I+tX'_m)\ \succeq\ I+t^2X_m'{}^\dagger X'_m .
\]
Hence that squared sum is at most \(\det(I+tX'_m)\), which is exactly \(\left(G_U(m,tP)/\mathrm{Pf}(CD_m)\right)^2\). Exterior Cauchy–Schwarz for the ordered rows gives the actual raw estimate
\[
 |\mathcal R_F(U)|\ \le t^{-k}\sqrt{\det(FF^\dagger)}\,G_U(m,tP).
\]
At \(m=0\) take the limit of the raw polynomials for arbitrary index; no charged saturated term is removed. For the ordinary raw \(\lambda\) contractions the exact finite auxiliary contact reconstruction is a sum of lower \(\psi\) exterior degrees with their known \(C^{-1}\) contact coefficients. Thus the physical blocking normalization \(t=b^{-1}\) reduces every \(\psi\) source of a fixed degree to the actual contact-subtracted scalar partition quotient rather than an artificial mass addition; the earlier degree-resolved reduction is sharper in the balanced sectors. The scalar ratio \(\int G_U(0,tP)/Z_N(0)\) is no larger than the previously studied ordinary positive local-mass ratio (interpolating \(X_m+sI\) for \(0\le s\le1\); the logarithmic derivative is the trace of an accretive inverse against a positive operator). These are distinct exact refinements, not an unconditional solution of that positive-ratio problem.
