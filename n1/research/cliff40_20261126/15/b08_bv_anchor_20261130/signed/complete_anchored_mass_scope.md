# Anchored mass transport and the unchanged physical acceptance

30 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/anchor_acceptance`.
Input PR #239: `a3332e6d445366384854f5ca3e9ce80ce0f28ff1`,
tree `1a7a69cf1cb888d6c0a810d61f577eb3deaec0c2`.
Issue 149, task `cliff40-15`, independent Wilson–Majorana BV/QME line.

**Scope.** This note applies the inherited exact source identities and
actual-current normalization to the anchor-first mass test. It adds
zero primary method groups, zero diagnostic groups and zero completion
credit. A complete signed anchor, a same-mass endpoint bracket with
determinant exclusion, and the original admissible small-ratio sequence
are not established. No inherited identity or current supplier is
counted again.

## 1. An anchor is an integrated original-source quantity

The unchanged family is

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad g_N^2=1/\log N,\qquad
\beta_N=4\log N,\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The hatted amplitudes are the original complete Wilson-weighted Haar
and Berezin integrals; thus \(\widehat c_2=Z_Nc_2>0\).
The full numerator \(P\), determinant \(\widehat\delta\),
readouts \(c_i,b_i,\tau_i\), and centered time difference
\(\partial_0^c\) retain the original condition's definitions.
An anchor at \(m=0\), if evaluated, would be exactly

\[
\left.\frac{P}{(Z_Nc_2)^2}\right|_{m=0}
=\left.
\frac{(\partial_0^c\widehat c_1)\widehat\tau_1
      -(\partial_0^c\widehat c_2)\widehat\tau_2}
     {\widehat c_2^{\,2}}\right|_{m=0}
=\left.
\frac{(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2}
     {2c_2^2}\right|_{m=0}.
\tag{2}
\]

The second equality uses the complete integrated Ward identity,
including the Wilson and cubic terms of \(B_0\). It is not a
fixed-gauge-field Ward identity. Both products in every expression
contain independent complete histories at the same mass. The
ordinary and gamma-zero readouts are retained before subtraction.

The test mass zero belongs to the admitted cap. Testing (2) does not
choose bare mass zero as the critical prescription: the original
condition explicitly rejects that replacement. Neither (2) nor
positivity of the source-free partition establishes its sign or its
vanishing. A fixed-field value, a trivial-field expansion, the
highest mass coefficient, or a changed-source observable is not an
anchor for (2). The inherited positive highest coefficient of the
full polynomial determines its eventual large-mass sign; it gives no
admissible mass at which that term dominates the complete polynomial.

An exact zero at an admitted mass would be an anchor. A certified
interval crossing zero can also be useful if signed transport later
places two endpoint intervals on opposite sides of zero. A strictly
nonzero anchor is therefore not an additional acceptance requirement.
What is required by the proposed route is an actual complete
interacting interval sufficiently narrow for the subsequent signed
comparison, with the actual denominator controlled.

## 2. Mass reflection does not remove the source defect

For the original Wilson operator \(D_W(m)=K+W+m\), the inherited
near-zero chiral change has Jacobian one and gives

\[
\begin{aligned}
(i\gamma_5)^TC D_W(m)(i\gamma_5)&=C(K-W-m),\\
\exp[-\lambda^TC(K-W-m)\lambda/2]
&=\exp[-S_f(-m)]\exp[\lambda^TCW\lambda],\\
\exp[\lambda^TCW\lambda]
&=\sum_{k=0}^{6N^4}
  \frac{(\lambda^TCW\lambda)^k}{k!}.
\end{aligned}
\tag{3}
\]

Here \(\gamma_5\) is the original four-spinor chirality matrix,
\(K\) the original odd kinetic operator and \(W\) the Wilson
operator in this display. The original source transformations are
\(\chi\mapsto i\gamma_5\chi\),
\(S_0\mapsto-i\gamma_5S_0\), and
\(T_0\mapsto-i\gamma_5T_0\). The corresponding original
readout signs are retained in the reflection calculation. The
factor in the second line of (3) is a full Grassmann insertion, not
a positive scalar source multiplier. For a two-gluino readout its
highest term vanishes by Grassmann degree; every term with
\(0\le k\le6N^4-1\) must still be retained. Each numerator
product has independent insertion powers in its two histories.

The normalized source-free mean of this factor is the positive partition
ratio \(Z_N(m)/Z_N(-m)\). That equality does not sign the
inserted readouts in (2). Varying the Wilson insertion retains both
its linear source contribution and the gauge-force cubic contact.
Consequently the near-zero transformation compares the original
source with its fully Wilson-inserted partner. It does not imply
oddness of the unchanged numerator or an exact zero at \(m=0\).
No center operation on the fundamental links changes this adjoint
Wilson defect. Any additional exact reflection must preserve the
original sources, spin structure and admitted mass domain to
transport an anchor for this task.

## 3. Exact physical normalization at the first required cutoff

The inherited complete-current theorem is an actual integrated
lower bound, with every electric and magnetic clover term, both
coherent orders, both thermal arcs and the full physical trace:

\[
\begin{aligned}
N^3Z_Nc_2(t)
&=\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2\\
&\ge
\exp[-(2200N-6800)N^3]\,
\beta_N^{-64(N-3)N^3}>0.
\end{aligned}
\tag{4}
\]

The index \(a\) is the complete original spinor index, and the
norm is the inherited Hilbert–Schmidt norm on the full physical
space. No spectral sector is selected. Formula (4) includes all
equal-transfer-eigenvalue current contributions. It is uniform on
the signed mass cap in (1). At \(N=36\), it yields exactly

\[
\begin{gathered}
t=12,\qquad\beta_{36}=4\log36,\qquad
36^3=46656,\qquad36^4=1679616,\\
(2200\cdot36-6800)36^3=3377894400,\\
64(36-3)36^3=98537472,\\
Z_{36}c_2(12)
\ge
\frac{e^{-3377894400}}
     {46656(4\log36)^{98537472}}>0,\\
\frac1{[Z_{36}c_2(12)]^2}
\le2176782336\,e^{6755788800}
            (4\log36)^{197074944}.
\end{gathered}
\tag{5}
\]

This is a genuine lower bound for the denominator of (2), not a
bare-current or vacuum reference. An explicitly evaluated complete
source upper bound can therefore produce a rigorous, possibly very
wide, normalized interval. A symmetric interval containing zero is
an actual enclosure but supplies no signed endpoint. Repeating (5)
does not constitute a new physical sign estimate.

The companion [complete conditional-Haar calculation](../haar/complete_conditional_haar_anchor_enclosure.md)
now gives the following actual two-sided enclosure at the test mass:

\[
\left|\frac{P(0)}{[Z_{36}(0)c_2(12;0)]^2}\right|
\le2304\,36^9\,8^{20155390}\,
e^{6755788800}(4\log36)^{197074944}
\left(1-36^{-8957952}\right).
\]

Its full source norm and center-weight envelope have been evaluated;
its signed physical center has not. This distinction prevents a
formal unevaluated integral from being labeled a numerical interval,
and prevents this genuine zero-containing interval from being
labeled a signed anchor. The companion proof counts the enclosure
once; its restatement here adds no method group.

A signed conditional-Haar certificate must also enclose the remaining
adjoint Haar integration after the selected fundamental center signs
and staple variables have been integrated. Its center must be a
certified contraction of the complete source products. Both electric
boundary kernels, the coherent spatial sums, every complementary
Pfaffian coefficient, and the Wilson sinh and even factors remain.
The original Pfaffian source polynomial supplies the continuation on
singular charts; individual inverse terms there are not evaluated
separately.

An exact expression still containing an unenclosed adjoint integral
does not yet provide the interval endpoints. A tail bound for a
single positive scalar kernel, or the weighted squared remainder
without its computed complete source contraction, does not produce
them either. The original cutoff is retained. In particular,
unweighted Haar cancellation cannot delete the weighted mixed term
in a squared source remainder. An actual finite enclosure may use
(5); a useful relative enclosure must resolve the signed source
at that same physical current scale.

## 4. Complete signed transport after an anchor

The original scalar insertion is
\(\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x\).
A superscript \(\Sigma\) on a hatted amplitude inserts this full
scalar polynomial in its indicated history. The inherited mass
identity is \(\partial_m\widehat\Phi=-\widehat\Phi^\Sigma\)
for every complete mass-independent source. The exact normalized
transport from the test mass zero to either admitted endpoint is

\[
\begin{aligned}
&\frac{P(m_\pm)}{[Z_N(m_\pm)c_2(m_\pm)]^2}
-\left.\frac{P}{(Z_Nc_2)^2}\right|_{m=0}\\
&=-\int_0^{m_\pm}dm\,
\Bigg\{
\frac{
(\partial_0^c\widehat c_1^\Sigma)\widehat\tau_1
+(\partial_0^c\widehat c_1)\widehat\tau_1^\Sigma
-(\partial_0^c\widehat c_2^\Sigma)\widehat\tau_2
-(\partial_0^c\widehat c_2)\widehat\tau_2^\Sigma}
{(Z_Nc_2)^2}
-\frac{2P\widehat c_2^\Sigma}{(Z_Nc_2)^3}
\Bigg\}.
\end{aligned}
\tag{6}
\]

All integrand factors are at the same mass. The complete two-mass
Pfaffian/resolvent identity, including its Pfaffian-density difference,
is the equivalent endpoint formula. It retains the full nilpotent
scalar-source series and all paired source contacts on singular
charts. The final term in (6) is the actual-current normalization
contact; no other mass's current distribution is substituted for it.

The scalar Ward contact cancels the apparent positive bare-mass
Wronskian term in the differentiated longitudinal identity. At
\(P=0\) only the last term of (6) vanishes. The four signed
scalar-inserted products remain. They are the specific signed pairing
whose integral must be estimated if transport is to sharpen a
controlled anchor. Their absolute polynomial majorants alone do not
give an orientation. A signed mass difference with no controlled
anchor determines a displacement, not either absolute endpoint sign.

For a certified interval at the test mass, combine its lower and
upper endpoints with certified lower and upper values of the full
signed integral (6). A bracket is obtained only when the resulting
intervals for the two admitted masses lie strictly on opposite sides
of zero. Both orientations are allowed. The argument may use another
admitted anchor instead of zero. Neither cap endpoints nor a
positive bare-mass slope are imposed.

The original spectral route also retains the full factor

\[
(\lambda_{r_2}-\lambda_{s_2})^2
 -(\lambda_{r_1}-\lambda_{s_1})^2
\tag{7}
\]

with its actual gamma-zero-weighted, two-history contraction in the
pinned longitudinal spectral identity. The transfer eigenvalues
\(\lambda_r\) have their original meaning. At a fixed transfer
gap, \((\lambda_r-\lambda_s)^2\) still contains the independent
geometric factor \(\lambda_r\lambda_s\). Conditioning on gap and
retained spatial parity does not identify that factor across
histories. The unweighted relation \(P=0\) cannot cancel (7).
Neither reflection nor paired-mass transport removes this term.

## 5. Same-mass determinant and the full regulator requirement

In the following identities \(W\) is the inherited discrete
Wronskian, \(G_+=-\partial_0^cc_2>0\), \(A\) is the complete
electric derivative norm, and \(C\) is the signed electric–magnetic
derivative contraction. These are the inherited meanings; the
Wronskian \(W\) here is distinct from the Wilson operator in (3).
The exact same-mass identities are

\[
\begin{aligned}
\frac{2P}{Z_N^2}
&=mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2,\\
2\delta&=W+c_1b_2-c_2b_1,\\
W&=c_1\partial_0^cc_1-c_2\partial_0^cc_2>0,\\
\delta&=\frac{W(A+C)}{G_+}
       +\frac{c_1P}{Z_N^2G_+},\\
P=0&\quad\Longrightarrow\quad
\frac{\widehat\delta}{(Z_Nc_2)^2}
=\frac{W}{c_2^2}\frac{A+C}{G_+}.
\end{aligned}
\tag{8}
\]

At a zero actually obtained inside the bracket, a certified nonzero
complete electric mean \((A+C)/G_+\) excludes a determinant
zero. Either sign is admissible. A quantitative determinant margin
controls the absolute value of the whole product in the last line
of (8). Positive electric norm alone, the stronger unproved
\(C>0\), and strict but unquantified Wronskian positivity do not
provide that margin. An estimate on a hypothetical or empty zero
set does not construct a mass.

The original regular-set alternative remains

\[
\frac{P}{\widehat\delta}
=\frac{mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2}
       {W+c_1b_2-c_2b_1},
\qquad
N\left|\frac{P}{\widehat\delta}\right|\longrightarrow0.
\tag{9}
\]

For every positive physical precision, all sufficiently large
required cutoffs must admit an original regular mass whose
\(N\)-scaled physical residual is smaller, with the actual choices
or effective selection data required by the construction. The same
manifest, original regulator family, mass domain, fixed coupling
data and any prescribed physical output-coupling constraint apply
to every child and every cutoff. A favorable subsequence cannot
replace the larger required family. A removable common zero is
allowed only with the originally required relative vanishing orders
and nearby regular prescription; the ratio is not defined merely by
declaring a common zero admissible.

An \(N=36\) interval, even if it gave a useful signed anchor and
bracket, would solve only that cutoff's test. Extension needs
same-source signed estimates for every required cutoff, controlled
relative to its actual \(Z_Nc_2\), together with its same-mass
determinant or residual control and all original selection and
coupling quantifiers. The explicit lower bound (4) is uniform but
does not make a fixed-cutoff signed calculation uniform. In
particular an even-period reflection cannot delete the required odd
members of the three-divisible family. No unique roots, positive
slopes, prescribed transfer gap, stronger residual rate, or uniformly
bounded mixing is introduced. The separate trajectory compatibility
and critical source/locality requirements stay in B08.4 and B08.5.

B08.3.3, B08.3.4 and B08.3.5 remain open. The reviewed value stays
\(1011/25=40.44\); \(809/20=40.45\) is not established.
The canonical ledger and direct Ward lane are unchanged.

All inherited inputs are whole files pinned in
`source_provenance.json`. This scope audit and the component reviews
are internal AI work, without external human or formal proof status.

## Pinned mathematical sources

- [Original condition](../../b08_bv_longitudinal_20261130/haar/inputs/original_condition.md),
  sections 2–6: original response, mass domain and admissibility.
- [Complete current and Ward identity](../../b08_bv_longitudinal_20261130/haar/inputs/current_and_ward.md):
  all original source, Wilson and cubic terms.
- [Actual long-current normalization](../../b08_current_comparison_20261128/temporal/complete_current_absolute_normalization.md),
  equation (3): inherited lower bound used in (4)–(5).
- [Complete mass-reflection defect](../../b08_bv_electric_origin_20261129/endpoints/complete_mass_reflection_defect.md):
  unchanged-source reflection and full Wilson insertion.
- [Complete joint-center numerator](../../b08_bv_longitudinal_20261130/haar/complete_joint_center_longitudinal_pairing.md),
  equations (3)–(7): independent histories, complete source brace and Wilson sinh.
- [Complete longitudinal spectral covariance](../../b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md),
  equations (14)–(16): retained gamma-zero-weighted gap-square mismatch.
- [Complete conditional covariance](../../b08_bv_conditional_20261130/conditional/complete_conditional_current_covariance.md):
  both retained parity channels and actual-current conditional normalization.
- [Complete two-mass source comparison](../../b08_bv_conditional_20261130/mass/complete_two_mass_center_resolvent.md),
  equations (4)–(13): full polynomial transport and scalar contacts.
- [Inherited signed acceptance](../../b08_bv_conditional_20261130/signed/complete_conditional_signed_scope.md),
  equations (9)–(15): same-mass determinant and original residual.
- [Structured character tail](../../b08_bv_current_margin_20261129/source/inputs/structured_character_tail.md),
  sections 4–5: full source contractions required for physical stopping.
- [Complete mass polynomial](../../b08_numerator_conditioning/mass/full_ward_numerator_calibration.md):
  positive highest coefficient without an admissible finite-mass sign.
