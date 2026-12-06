# Native SU(2) signed curvature: exact Wilson-force range and complementary flux

For B08.5 use the original gauge-integrated signed source contraction from B085_SOURCE_DRESSED_SIGNED_WILSON_CURVATURE_KY_FAN_GATE.md, with either its actual p_A or raw D2 and denominator Z_A. Write W=C_col exp(-β S), S=Σ_p (1−Re tr_F(P_p)/2), with the native positive collar C_col. Any fixed alternate normalization of the fundamental Wilson action rescales β in the identities below. AP transports remain in the original fermion source and paths.

## 1. Exact covariant decomposition of the curvature, not a modulus

For any based oriented plaquette quaternion P_p=q_{0p}+q_p, q_p imaginary, define the orientation of the cross product by quaternion multiplication. Then
\[
 \operatorname{Ad}_{P_p}-I
 =2q_{0p}[q_p]_\times+2(q_pq_p^{\mathsf T}-|q_p|^2I).
\]
Every actual Wilson curvature commutator term expands into a fixed number of signed oriented plaquette path differences. In each difference, factor out the second path on the right and transport the based plaquette to the chosen frame (if the orientation reverses, conjugate and negate q_p). This converts the original integrated spin-color trace to
\[
 X_w=\frac{1}{Z_A}\int e^{-\beta S} C_{\rm col}
 \left[\sum_p q_p\cdot A_p+R_{\rm ev}\right]d\mu_H.
\]
Here A_p is the exact coefficient of the displayed cross-product matrix after multiplication by the original ordered paths, actual JΠ_gFΠ_gJ†, and the chosen raw weight w, including the multiplier 2q_{0p}. R_ev is the same contraction with 2(q_pq_p^T−|q_p|²I); in particular its local curvature factor is quadratic, while its spin-color weight has not been replaced. The definition uses a real part if the intermediate individual path traces are complex; the full signed contraction is real. This is an exact decomposition at any admitted gauge history, not a first-order expansion or a spin average.

## 2. Link-to-plaquette incidence and Wilson integration by parts

Use left tangent coordinates U_e(t)=exp(t v_e)U_e, v_e imaginary quaternion in the source frame of directed link e. For a path occurrence p=(e_1^{s_1},…,e_4^{s_4}), let R_j be the prefix preceding occurrence j as an SU(2) matrix. Define the row of the real covariant incidence D_U by
\[
 (D_Uv)_p=\sum_{j:s_j=+1}\operatorname{Ad}_{R_j}v_{e_j}
          -\sum_{j:s_j=-1}\operatorname{Ad}_{R_jU_{e_j}^{-1}}v_{e_j}.
\]
Differentiate the factors, including the inverse link, to get δP_p=(D_Uv)_pP_p exactly. Since the real part of the product of imaginary quaternions is minus their Euclidean dot product, δ S=⟨q,D_Uv⟩. Thus the original fundamental Wilson score in link frames is exactly D_U^*q. This identity is equivariant under all independent site gauge transformations; left multiplication derivatives are Haar divergence-free for constant tangent coefficients.

For any smooth gauge-covariant link field v of compact support in the smooth admitted region, Haar integration by parts gives
\[
 \int e^{-\beta S}C_{\rm col}\langle q,D_Uv\rangle\,d\mu_H
 =\beta^{-1}\int e^{-\beta S}\operatorname{div}_H(C_{\rm col}v)\,d\mu_H.
\]
Use the original product Haar on links and, for gauge-invariant integrands, the same equality for its pushforward to gauge orbits. If the collar is a sharp indicator its distributional derivative gives a boundary term, not zero by fiat. With smooth collar, record both C_col div_H v and ∇C_col·v. If A contains nonsmooth spectral projections or singular raw weights, throughout use smooth finite-cutoff spectral regularizations and/or a weak divergence with control of the limit; this identity does not bound those derivatives or assert differentiation through hard spectral cuts.

For a smooth A and ε>0 use the exact Tikhonov decomposition
\[
 v_\epsilon=(D_U^*D_U+\epsilon^2 I)^{-1}D_U^*A,\qquad
 A_\epsilon^\perp=A-D_Uv_\epsilon
 =\epsilon^2(D_UD_U^*+\epsilon^2I)^{-1}A.
\]
Then
\[
 Z_A X_w=\beta^{-1}\int e^{-\beta S}\operatorname{div}_H(C_{\rm col}v_\epsilon)\,d\mu_H+
  \int e^{-\beta S}C_{\rm col}(\langle q,A_\epsilon^\perp\rangle+R_{\rm ev})\,d\mu_H.
\]
All derivatives of the raw mark, actual dressing, local sources and their contacts occur in the first integral; no tilt or new normalizer. The exact divergence is written without problematically choosing a differentiable pseudoinverse across changes of rank. At one history, in the ε→0 limit the complementary term is the pairing with proj_(ker D_U^*) q, regardless of singular values. A direct estimate uses ||v_ε||≤||A||/(2ε), and each link derivative obeys
\[
 (D^*D+\epsilon^2)v_\epsilon'
   =D'^*(A-Dv_\epsilon)+D^*(A'-D'v_\epsilon).
\]
These expressions are finite and explicit but do not imply a uniform physical scale for the divergence. At an exactly flat history U^0 with P_p=1, q(U)=D_{U^0}a+O(a^2) in genuine chart U_e=exp(a_e)U_e^0. Consequently the component tested against any fixed covector in ker D_{U^0}^* starts at second order there. There is no such claim for a blind replacement of the actual native law by a flat chart.

## 3. Exact force-null curved history on the canonical torus

For a periodic N^4 lattice, θ=2π/N², choose fundamental spin-independent links in the fixed SU(2) subgroup exp(e_3 a):
\[
 U_1(x)=\exp(-e_3\theta x_2),\quad
 U_2(x)=\begin{cases}1&x_2<N-1,\\
       \exp(e_3\theta N x_1)&x_2=N-1,\end{cases}
 \quad U_3=U_4=1.
\]
For oriented p=12, P_p=exp(e_3θ) at every site, including both wraps; the only wrap correction to the exponent is an integer multiple of N²θ. All other plaquettes equal 1. Hence this history lies strictly inside any fixed positive plaquette cap for sufficiently large N (one can use all relevant multiples of three tending to infinity). It is not a frozen toy gauge identity: the fields satisfy the native periodic link rules, and AP signs belong to fermion shifts and do not alter these gauge plaquettes. Each adjoint prefix fixes e_3. Every 1- or 2-directed link touches two such plaquettes with opposite link incidence, so (D_U^*q)_e=0 there; in directions 3,4 the incidents are all q=0. Therefore the actual signed Wilson force vanishes identically although q_p=sin θ e_3 is nonzero in the 12 direction. A commuting temporal holonomy can be appended without changing this conclusion. For b~N, b²|q_{12}| is bounded above and below by positive N-independent constants at large N. At these histories the exact ε remainder has ⟨q,A_ε^⊥⟩=⟨q,A⟩ for any A, irrespective of ε. A pointwise scheme using solely the force to suppress every linear plaquette contraction cannot be correct, even deep in the actual collar. The example neither fixes the value of the actual A there nor proves a nonzero Wilson-weighted ambient contribution. It identifies which projection even a perfect native force estimate cannot see.

Next quantitative target: derive cut-uniform complete divergence bounds for the actual p_A/D2 marks, and control the original covariantly coclosed curvature pairing separately (e.g. by a same-measure symmetry of the actual dressed source, an admissible Hodge estimate with harmonic subtraction, or direct bounds in that subspace). The quadratic R_ev still has the original source factor. No absolute curvature norm, Ward gate closure, or score credit is claimed.
