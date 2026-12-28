# Exact actual first Wilson-step classical stationary quartic on a Cartan affine/quadratic probe

Primary November PDF 693327be07b624cd7c98344da10f6c6bab533fbb at commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02: §7.1 actual centered weight, line and rooted frame; (8.35) rooted linear correction; (9.22) stationary exchange; Lemma16.1 actual top action Wilson exactly, including all top initialization remainders. This is a first-step lifted polynomial probe, not the fine Hessian contraction h_E or the selected full physical history.

Use the actual top Wilson action AW=sum_p(1−cos theta_p) on commuting SU2 angular links, not merely the \ell-metric part of the startup. Its full quadratic form is standard d* d in unit quaternion coordinates. Set coarse logarithmic Cartan input
\[
 B_i(y)=e(\epsilon B y_j+\eta y_j^2),\qquad B_k=0,\quad k\ne i,\quad i\ne j.
\]
The scalar B is fixed. This is a formal polynomial test on the cover: use the original exponentially summable quadratic response and fixed moment estimates or the Taylor jets of plane waves, not a periodic unbounded field. The unique stationary linear field modulo true fine gauge is
\[
 v_i(x)=e\big[\epsilon B x_j/L^2+\eta(x_j^2/L^3+d)\big],\quad v_k=0,\quad
 d=L^{-1}(2/\kappa-m_2), \quad m_2=E(Y/L)^2.
\]
Proof: all fine link directions are smooth as polynomial tests. The affine part has zero fine curvature divergence and exact coarse line-mean reproduction. For the quadratic part the fine Maxwell row is −2/L³ on every i-link. The coarse line-mean mismatch Q1v−B on every i-bond is m2+Ld=2/κ. The original uniform centered weight has equally distributed residue masses modulo L in every axis (convolution preserves the uniform residue law). Hence the transpose of the line-mean row maps the constant coarse i-vector to L/L⁴=L^-3 at every fine i-link. The rooted gradient correction in (8.35) is killed by the constant coarse divergence-free test under transpose. For other coarse directions the matching linear result is zero: original predictor covariance, reflection in the i-axis through the root followed by Cartan color inversion, and uniqueness force Q_k=1 for k≠i on this Cartan field. This proof works on the cover because that reflection preserves the complete input when accompanied by color inversion, and fixes any k!=i coarse bond at the chosen root. At every coarse root its translated reflection has the same property. Therefore the full flat stationary linear equation holds, including all open color directions by covariance, and the actual analytic-germ two-point stationary map selects this representative modulo gauge. Uniqueness follows from the original completed inverse and weighted moments; equivalently apply the inverse symbol to the distributional polynomial wave jets, with the actual gauge representative retained. We did not assume the field satisfies an arbitrary tree gauge: the primary (9.22) formula is independent of the stationary gauge representative.

For these actual Cartan external fields the entire cubic exchange term vanishes. The full classical joint action is gauge invariant under constant color conjugation. The stabilizer of e fixes v_B and B and forces the fine derivative f_B of the cubic joint action to be Cartan valued. A rotation taking e→−e makes the restriction of the joint cubic polynomial to all Cartan variables zero (homogeneous odd degree). Consequently the derivative along every Cartan variable is zero at the Cartan point, so f_B=0. This is a statement about the classical full action at the first step in its centered joint coordinates including frame gauge degrees, not about a quantum graph or a single arbitrary noncovariant chart. The exchange scalar is gauge independent and zero in this representative.

By (9.22) the stationary quartic value on the probe is consequently the direct quartic action on v_B. For the literal one-cell density of the original Wilson fine plaques and coarse noise, choose coarse root y=0, fine plaque anchors in its centered block and use the original positively oriented face convention. Only ij plaquettes are nontrivial; their angle up to orientation is
\[
 \epsilon B/L^2+\eta(2x_j+1)/L^3.
\]
The constant d cancels. The mixed epsilon² eta² coefficient of the Wilson density is
\[
 -\frac{B^2}{4L^{10}}\sum_{x\in\mathrm{block}}(2x_j+1)^2
 =-\frac{B^2(L^2+2)}{12 L^6}.
\]
The count is L³ times the centered one-coordinate sum. This is the literal lower-corner plaquette assignment; not a canonical local density modulo total derivatives.

The original translated frame cancellation on the i-bond at the root gives nonlinear predictor angular value
\[
 q(\epsilon,\eta)=\eta Ld+\arg E\exp(i[\epsilon B Z+\eta Z^2]),\quad Z=Y/L.
\]
At epsilon zero, the eta derivative is Ld+m2=2/κ; at nonzero epsilon its first correction is \(-\epsilon^2 B^2(m_4-m_2^2)/2\). The external coarse angle at this root is zero. The noise action κ(1−cos q) therefore contributes the mixed coefficient \(-B^2(m_4-m_2^2)\); the constant and pure-eta powers from the chord quartic carry no epsilon² because q(epsilon,0)=0 exactly. All k≠i bond noises at that root vanish by the exact reflection/color argument above.

For this actual single step and this literal direct per-cell density representation of the classical stationary quartic, the mixed coefficient is thus
\[
 -B^2\left[\frac{L^2+2}{12L^6}+m_4-m_2^2\right].
\]
In L=3,J=6, the exact value is \(-3035 B^2/8748\). The generated noise portion is \(-28B^2/81\), which dominates the local Wilson portion \(-11B^2/8748\) here. As L→∞ at fixed J, the generated noise portion remains \(-B^2 J(5J-3)/360\), and the literal direct Wilson portion tends to zero as L^-4. This is a nonzero generated stationary quartic polynomial-direction density in an actual top Wilson step; it controls this precise probe, not the physical E mirror or a multiscale selected h_E, since the latter contracts all fine/coarse open directions on the actual inherited metric. The local representative was chosen explicitly, so the coefficient need not be invariant under arbitrary density telescoping and does not alone determine a translation-invariant Fourier coefficient. Structural L3,J6 is not a claim that the large-ratio delayed schedule actually takes those values. No numerical fitted κ, β, or renormalized physical operator coefficient claimed.

## Independent audit
Independent 944_ward_math: narrow math ACCEPT lifted Cartan stationary quartic with exact chart qualifications. Q1 transpose constant i-row L^-3 from uniform residue, mismatch 2/κ offsets Maxwell −2/L³. Color stabilizer forces cubic derivative Cartan, inversion kills odd Cartan restriction in literal covariant chart. Per-cell count yields Wilson −(L²+2)/(12L⁶), noise −Var(Z²), L3J6 −3035/8748. Chosen density representative of polynomial-direction germ, not h_E, Fourier coefficient or selected physical scheme.
