# Negative original compact Ward numerator at each fixed cutoff

Task `cliff40-16`, Wilson–Majorana B08.3.3, Issue #150; continuation of
PR #292. Human operator: Li Botao. Derivation: OpenAI ChatGPT,
GPT-6 Astra Pro, `actual_sign`. The mass-domain extension is separately
reviewed by `mass_bracket`. All source currents, compact link variables,
Majorana signs, both temporal arcs and the two independent histories are
retained. This note does not assert the sign on the prescribed running
coupling `beta = 4 log N`.

## 1. Exact claim and source pins

At bare mass
\[
 m=-\frac12,\qquad t=N/3,\qquad 3\mid N,\quad N\ge36,
\]
the full **compact ordered leading value** of the original Ward numerator
is strictly negative. Here “ordered leading value” means the original
complete compact gauge integral at this fixed period, divided by its
signed vacuum and the common positive coupling factors, followed by
\(g\downarrow0\). It includes the constant holonomy commutator covariance. The smallest
singular value of its complete normalized derivative matrix is strictly
greater than \(1/4\) at every admitted period.
For each fixed admitted \(N\) there consequently exists a finite
\(\beta_N\) such that
\[
 \boxed{P_N(-1/2,\beta)<0\quad\text{for every }\beta>\beta_N.}
 \tag{1}
\]
Equation (1) concerns the original integrated signed theory. The bound
\(\beta_N\le4\log N\) is not established.

The exact original compact covariance is [PR 81, Section 1, equation (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md).
Its full finite-part expansion is [fixed_period_compact_ward_log.md,
equations (1)–(7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b3b30aa366f6eab57bb95daf1226164fc4b7686f/n1/research/stage45_ordered_physical_ward_20261128/fixed_period_compact_ward_log.md).
The newest [compact zero-mode dictionary](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d1780556db6877e8de47bc1bfd4e7d08b2d101c/n1/research/openai_november_reproduction_20261201/majorana_elimination/fixed_period_compact_ward_sign.md)
is used together with the already reviewed complete nonzero-mode proof
[wide_negative_thermal_comparator.md](wide_negative_thermal_comparator.md).
The latter's published input is `731ea6968ccb6b9f9aaf82b65c20de86a95c8619`.
All raw leading bounds below use exactly its explicitly declared common
comparator units; the final sign (1) is unchanged when original units are
restored.

## 2. The mass-domain extension is justified before taking the limit

The compact Laplace arguments act on the complete finite polynomials
\(p_m(U)\) and \(p_O(U,m)\), without dividing by a configuration-dependent
Pfaffian. Their gauge action, Haar Jacobian, Hessian and central rank-one
cone do not depend on the bare mass. The required positive central vacuum
coefficient persists on a compact neighborhood of \(-1/2\).

To check this directly, use any flat commuting holonomy and its shifted
Fourier momenta, including the physical antiperiodic temporal seam. The
free Wilson symbol obeys the exact identity
\[
\begin{aligned}
 D_m(k)^\dagger D_m(k)
 &=\left[m+\sum_{\mu=0}^3(1-\cos k_\mu)\right]^2
      +\sum_{\mu=0}^3\sin^2 k_\mu\\
 &=m^2+2(1+m)\sum_{\mu=0}^3(1-\cos k_\mu)\\
 &\quad+2\sum_{0\le\mu<\nu\le3}
       (1-\cos k_\mu)(1-\cos k_\nu).
\end{aligned}
\tag{2}
\]
For \(-3/4\le m\le-1/4\), this is at least \(1/16\) times the spin
identity. At \(m=-1/2\) it is at least \(1/4\). Thus every flat symbol
has a uniform nonzero singular gap on that mass neighborhood.

At a central holonomy all adjoint shifts are trivial. Along the mass path
from positive mass to this neighborhood a zero would require all
\(\sin k_\mu=0\) and \(m=-2j\) for an integer \(j\ge0\).
The only potential mass on that path is zero, where antiperiodic time
excludes the all-zero momentum. Hence the original free Pfaffian stays
strictly positive. This covers odd periods too: a temporal mode at
\(\pi\), when present, contributes at least two to the Wilson scalar
and is not a zero at mass zero. Continuity over the connected commuting
flat-holonomy family, using (2), also keeps its orientation positive on
the negative mass neighborhood.

All derivatives in the compact proof are derivatives of these finite
source polynomials and of smooth central coefficients. At fixed \(N\)
they are uniformly bounded on the displayed compact mass interval. The
same central logarithmic coefficient is strictly positive there. The
compact proof therefore extends to \(-1/2\), with all noncentral flat
sectors and the central commutator retained. No uniformity in \(N\) has
been inserted into the inherited Laplace remainder.

## 3. Restore the complete compact spatial-zero term

Use the published source's \(p_\pm(0)\), the two original electric
spatial-zero readings before the compact correction:
\[
 p_+(0)=\frac{6\,2^{-t}}{N^4(1+2^{-N})},\qquad
 p_-(0)=\frac{6\,2^{-(N-t)}}{N^4(1+2^{-N})}.
 \tag{3}
\]
Their exact centered derivatives are \(-3p_+(0)/4\) and
\(+3p_-(0)/4\). The compact color-traced curvature covariance at
spatial zero has electric coefficient \(-2/N\) and magnetic coefficient
\(+1/N\), before electric reflection. Consequently the compact electric
reading in spin \(\sigma\) is \(2p_\sigma(0)/3\), and its magnetic
reading is \(p_{-\sigma}(0)/3\). The full zero-mode norm and the
mixed electric/full reading are therefore, explicitly,
\[
\begin{array}{c|c|c}
 &\text{full norm}&\text{electric/full mixed reading}\\ \hline
 +&(2p_+(0)+p_-(0))/3&2p_+(0)/3\\
 -&(2p_-(0)+p_+(0))/3&2p_-(0)/3 .
\end{array}
\tag{4}
\]
Their centered derivatives are obtained by applying the two multipliers
just stated, before combining the terms. Nothing changes at any nonzero
spatial momentum.

In the exact folded notation \(A_E,A_B,L_E,L_B\) of the previously
proved comparator, replace their spatial-zero contributions by
\[
\begin{array}{c|c}
 A_E&(p_+(0)-p_-(0))/4\\
 A_B&(p_+(0)-p_-(0))/8\\
 L_E&-(p_+(0)+p_-(0))/4\\
 L_B&-(p_+(0)+p_-(0))/8 .
\end{array}
\tag{5}
\]
Indeed multiplying the original \(3/8\) electric coefficient by
\(2/3\) gives \(1/4\), while its magnetic counterpart is \(1/8\).
Substitution gives exactly
\[
 \partial Q_\sigma=-A_E+\sigma L_E,\qquad
 \partial p_\sigma=-(A_E+A_B)+\sigma(L_E-L_B),
\]
\[
 \boxed{P=4(A_B L_E+A_E L_B).}
 \tag{6}
\]
Each factor in (6) is a complete integrated leading row. The formula
continues to be the two-history determinant.

Since \(t=N/3<N/2\), equation (3) gives \(p_+(0)>p_-(0)>0\).
Every newly displayed zero contribution thus has the favorable sign:
\(A_E,A_B>0\) and \(L_E,L_B<0\). In particular the zero contribution
alone would give
\[
 P_{\text{zero alone}}=-\frac14
      \left[p_+(0)^2-p_-(0)^2\right]<0.
 \tag{7}
\]
Equation (7) is only an algebra check. The full assertion uses all modes
and all cross products in (6), rather than discarding them.

## 4. Every period, including the complete finite prefix

For \(N\ge96\), the six original nonzero axial modes alone give
\[
 A_E,A_B\ge\frac1{10}N^{-4}2^{-N/3},
\]
while their contribution to each \(L\) is at most
\(-9N^{-4}2^{-N/3}/35\). The entire potentially positive remainder of
all other nonzero modes is at most
\(N^{-4}2^{-N/3}/20\). These are equations (17), (18) and (20) of the
published proof. They did not use the size of its old zero contribution.
With the favorable compact terms (5), the complete result remains
\[
 L_E,L_B\le-\frac15N^{-4}2^{-N/3},\qquad
 \boxed{P\le-\frac4{25}N^{-8}2^{-2N/3}.}
 \tag{8}
\]
All retained full norm weights remain nonnegative by the same exact
weighted-variance identity. The compact zero terms in (4) are positive.
The separate [uniform matrix certificate](compact_uniform_matrix_margin.md)
now gives, at **every** integer \(N\ge96\),
\[
 \det\begin{pmatrix}
 \partial p_+/p_+&\partial Q_+/p_+\\
 \partial p_-/p_-&\partial Q_-/p_-
 \end{pmatrix}<-\frac7{16},\qquad
 \|\text{normalized derivative matrix}\|_{\mathrm F}^2<\frac{49}{16}.
\]
That proof uses exact interval bounds on reciprocal-period intervals,
together with an explicit bound on the entire remaining mode sum.
Its independently reviewed computation is not a sampled sequence of
periods. Dividing the determinant magnitude by the Frobenius norm gives
\[
 \boxed{\sigma_{\min}>\frac{7/16}{7/4}=\frac14.}
 \tag{9}
\]

The exact program [verify_compact_negative_thermal.py](verify_compact_negative_thermal.py)
loads the hash-bound published rational verifier, retains its complete
nonzero-mode rows, and implements precisely the three differences in (4)
for the full norm, its centered derivative and its mixed centered row.
The full run covers \(N=36,39,\ldots,93\). Every prefix period satisfies
\[
 \frac{P}{2p_+p_-}<-\frac12,\qquad
 \frac{\widehat\delta}{2p_+p_-}>\frac34,\qquad
 \|\text{normalized derivative matrix}\|_{\mathrm F}^2<4.
 \tag{10}
\]
Thus its smaller singular value is strictly greater than \(1/4\).
All asserted endpoints are rational outward intervals; the previous
integer-square-root and signed Taylor remainders are reused unchanged.

## 5. Actual compact sign and the unpaid uniform coupling estimate

At each fixed \(N\), use the original vacuum-normalized two-clover
readings and divide each by the same positive \(g^2\). The
compact Laplace theorem gives convergence of all six source readings,
including their centered differences, to the complete values proved
above. Their full norms converge to strictly positive quantities.
The normalized real matrix consequently converges to an invertible
matrix of strictly negative determinant. Its determinant remains
negative for every sufficiently small positive \(g\). In fact both actual
full norms are strictly positive at every finite
\(\beta>0\), including \(4\log N\), by the independently reviewed
[complete-current mass-domain extension](compact_mass_domain_and_current_positivity.md),
Section 1. Their positivity is therefore not an additional hypothesis
of a comparison at the prescribed coupling. The full raw
numerator is this determinant multiplied by the positive product of the
two original physical full norms and by \(2Z_N^2\), with the common units restored.
This proves (1). More quantitatively, at any finite positive coupling an
operator-norm difference less than \(1/4\) between the actual normalized
matrix and the compact matrix is sufficient: the whole straight segment
is invertible by (9)–(10), so its determinant remains negative. Actual
row positivity is already unconditional. This sufficient comparison
bound has not been proved at \(\beta=4\log N\). The [all-\(m>-1\) signed partition theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/normalization/explicit_signed_partition_floor.md) gives
\(Z_N>0\) throughout this argument.

This implication is stronger than a statement only about a chosen
noncompact reference: the limiting compact theorem and its persistence
concern the original finite gauge integral. It nevertheless has the
quantifiers
\[
 \forall N\ \exists\beta_N\ \forall\beta>\beta_N,
\]
whereas the requested B08.3.3 input fixes \(\beta=4\log N\) at every
admitted period.

The obstruction to substituting this running stiffness is explicit in
the inherited compact logarithmic expansion. Each source's leading
correction has numerator
\[
 \frac{\mathcal F_{O,N}(m)}{A_N(m)}-\frac{c_O^{\rm h}(m)}3,
\]
and is divided by \(\log\beta\). The finite part
\(\mathcal F_{O,N}\) integrates the full noncentral flat-holonomy set;
its sign and its size relative to the physical long-clock rows have not
been bounded uniformly in \(N\). The remaining error is also only
controlled at fixed \(N\). At \(\beta=4\log N\) the displayed divisor
is \(\log(4\log N)\); pointwise convergence alone does not control the
coefficient or the remainder on that diagonal sequence.

The newer exterior-curvature estimate also does not close this step.
Its [precise theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d1780556db6877e8de47bc1bfd4e7d08b2d101c/n1/research/openai_november_reproduction_20261201/majorana_elimination/exterior_curvature_signed_ward_error.md)
holds on \(-b/\beta\le m\) for fixed strict angular or subpole
coefficient \(b\), and supplies an absolute signed error. The fixed mass
\(-1/2\) eventually lies outside that domain, and a relative signed
lower margin is not part of that theorem. No extension of it is assumed.

The requested running-coupling sign, critical-cap root and compatible
all-depth trajectory remain open. No score change is requested.
