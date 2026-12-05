# Symmetry-averaged full plaquette transversal: exact native Ward response as gauge heatbath Dirichlet

Start with the exact periodic plaquette-transversal pattern in the Ward lane: on the parity \(Q_4\) cube use its stated matching so that each face has one pivot, and lift it to an even isotropic four-torus. Use the finite uniform orbit of this pattern under translations and hypercubic coordinate permutations/reflections. This is an **algebraic average of decompositions on the same fields**, not a new gauge law or a fermion symmetry assumption. In particular a rotation that interchanges an AP and spatial direction need not preserve the physical fermion marks: the marks do not get rotated; only the pivot pattern, which concerns the Wilson gauge factor, is moved. Geometric symmetry ensures that for every actual elementary face \(p\), the unique selected edge for that face is uniformly any of its four.

Use the original positive Wilson-Haar law \(\pi_\beta\), with Wilson score \(S=\sum_p s_p\) in a fixed unnormalized convention. For each link \(e\) let \(S_e=\sum_{p\ni e}s_p\), and \(P_e\) denote conditional expectation given all links except \(e\), under \(\pi_\beta\). Every assertion below holds for any real **raw signed Pfaffian/cofactor row** \(F\), including the real full protected linear combination of rows at a fixed \(\beta\). We do not drop the physical vacuum term or divide inside a child.

For a fixed pivot pattern \(P\) write \(\mathcal G_P\) for the complement. The Wilson law conditional on that exterior is a product over pivots because no term contains two pivots. If the selected edge on \(p\) is \(e\), then
\[
 E_{\pi_\beta}[s_p\mid\mathcal G_P]=P_e s_p
\]
pointwise. Its true one-edge staple depends only on the complement: all other links of every face adjacent to \(e\) are nonpivots. Averaging this equality over the symmetry orbit gives
\[
 \overline{E[S\mid\mathcal G_P]}=\frac14\sum_e P_e S_e,\qquad
 S-\overline{E[S\mid\mathcal G_P]}=
 \frac14\sum_e (I-P_e) S_e
 =\frac14\mathcal L S,\quad
 \mathcal L=\sum_e(I-P_e).
\]
The last equality is exact since \(S-S_e\) does not depend on \(e\); equal use of every edge of each face provides precisely \(1/4\), not \(1/6\). The actual protected \(F\) remains fixed across the orbit, including AP phase, source clock, original Pfaffian and physical vacuum subtraction.

It follows that the mean of the exact within-pivot Wilson response is
\[
 \overline{E[\operatorname{Cov}(F,S\mid\mathcal G_P)]}
  =\tfrac14\langle F,\mathcal L S\rangle_{\pi_\beta}
  =\tfrac14\sum_e E[\operatorname{Cov}(F,S_e\mid \mathcal F_{\ne e})].
\]
The actual mean between response is \(\langle F_c,(I-\mathcal L/4)S_c\rangle_{\pi_\beta}\), with subscript \(c\) denoting centering under the original positive Wilson law and no sign change to \(F\). This is the same exact original total \(\operatorname{Cov}(F,S)\) for every pattern; averaging alone does **not** remove the between term. The Dirichlet form is with the real reversible single-link Wilson heatbath, not independent pivots under the signed fermion law. When the full normalized mass/Ward derivative is used, the actual complete protected \(F\) still contains its \(D Q\,F\) combination and subtracted physical vacuum row.

A concrete sufficient comparison for an ambient sign is now a **mixed** Dirichlet estimate, not positivity of \(\mathcal L\) on a single vector. For example \(\langle F_c,\mathcal L S_c\rangle>4|\langle F_c,(I-\mathcal L/4)S_c\rangle|\) certifies positive total response; the reverse absolute comparison certifies negative response. Alternatively if an original-gauge heatbath Poisson solution \(\mathcal L u=S_c\) is available in form domain on the full positive gauge law, the total protected response equals \(\sum_e\langle (I-P_e)F,(I-P_e)u\rangle\); approximate \(u\) may be used with the explicit error \(|\langle F_c,S_c-\mathcal L u_{\rm app}\rangle|\). This case requires a true mixed comparison or source-relative error, not a gauge mixing claim. No ambient sign or score is given by the exact algebra.

The independent four-color partition of the actual links supplies the same terms as the symmetry average on even tori. On odd tori translated collars leave a deterministic averaged seam fraction; move the proportional original score covariance to the other side and divide by the covered fraction, leaving the same identity. The between term is not assumed zero.