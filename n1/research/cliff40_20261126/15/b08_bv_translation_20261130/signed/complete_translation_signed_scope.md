# Translation selection, the paired Wilson insertion, and original acceptance

30 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/translation_scope`.
Input PR #239: `ad7f44f74b498d4f825d7c48bc909ede3d567cd9`,
tree `406608ae57689d37212ab279fb86d2860363c2db`.
Issue 149, task `cliff40-15`, independent Wilson–Majorana BV/QME line.

This scope record applies the complete translation and signed-moment
calculations to the unchanged original acceptance. It adds zero primary
method groups, zero diagnostic groups and zero completion credit.
An identity that resolves characters or rewrites a signed moment is
distinguished from a certified physical sign of that moment.

## 1. The original and staggered bilocals are distinct neutral observables

Retain throughout

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta_N=4\log N.
\tag{1}
\]

The hatted readouts are the complete original Wilson-weighted Haar
and oriented Berezin integrals. Their original actual normalization
is \(\widehat c_2=Z_Nc_2>0\). The original momenta are the integer
spatial translation labels \(\mathbf p,\mathbf q\) modulo \(N\).
The original complete centered \(S_0\) and \(T_0\) sources and
both original readouts \(\ell_1,\ell_2\) retain their complete
spinor contractions.

The Wilson insertion \(\lambda^TCW\lambda\) is summed over the
entire lattice and is translation invariant. Here \(W\) is the
original Wilson difference and \(C\) is the original charge
conjugation matrix. Every full power of that insertion is neutral.
For the complete two-source coefficient, a translation by
\(\vec a\) multiplies the two source characters by

\[
\exp\!\left[\frac{2\pi i}{N}
(\mathbf p+\mathbf q)\cdot\vec a\right].
\]

Averaging the exact change of integration variables over every
translation gives

\[
\frac1{N^3}\sum_{\vec a}
\exp\!\left[\frac{2\pi i}{N}
(\mathbf p+\mathbf q)\cdot\vec a\right]
=\mathbf1_{\{\mathbf p+\mathbf q=0\pmod N\}}.
\tag{2}
\]

This selection rule concerns the total character of the entire
source coefficient, with both source insertions retained. In
particular the complete probe at the origin is expanded along with
the sink. Exact Fourier inversion and (2) give

\[
\begin{aligned}
&\widehat{\ell_i\!\left(
\left[\sum_{\vec x}e^{-2\pi i\mathbf p\cdot\vec x/N}
(\partial_0^cS_0)(t,\vec x)\right]\chi(0)^T\right)
(\lambda^TCW\lambda)^k}\\
&\qquad=\frac1{N^3}\widehat{\ell_i\!\left(
\left[\sum_{\vec x}e^{-2\pi i\mathbf p\cdot\vec x/N}
(\partial_0^cS_0)(t,\vec x)\right]
\left[\sum_{\vec y}e^{2\pi i\mathbf p\cdot\vec y/N}
\chi(0,\vec y)\right]^T\right)
(\lambda^TCW\lambda)^k},\qquad i=1,2.
\end{aligned}
\tag{3}
\]

The identical full formula holds for the original \(T_0\) source.
Every integral in (3) has the same mass, coupling and complete
Pfaffian polynomial. The original spatial sum has \(\mathbf p=0\).
For even \(N\), its staggered partner has
\(\mathbf p=(N/2,N/2,N/2)\), and the probe carries the opposite
character. Both complete bilocals therefore have total character
zero. Their relative source momenta differ; neither is removed by
(2). A genuinely unmatched sink/probe character vanishes, but such
a coefficient is not one of the surviving original numerator
products.

The two histories are independent. Their full measure has separate
spatial translation actions, so (2) applies in each history. It
does not equate the two histories' relative source momenta. Every
term in the zero-mass paired-insertion defect is a product of two
neutral complete bilocals. Neither the ordinary nor the gamma-zero
signed product is removed by independent translations. The gamma-zero
matrix acts on spinors and commutes with spatial translations; it
cannot change this character conclusion or supply a sign.

For odd \(N\), the alternating coefficient is not a single character
of the periodic spatial group. Its complete periodic character
expansion retains all original momenta, as computed in the translation
note. The full staggered mass substitution additionally changes the
spatial and temporal spin structures. Expanding the finite source
coefficient in the original theory does not identify that theory
with the different reflected spin structure.

## 2. Reflecting both complete insertions retains scalar contacts

The original scalar insertion is
\(\Sigma=\tfrac12\lambda^TC\lambda\), with its full site sum.
Under the even-period field substitution
\(\lambda(x)\mapsto i(-1)^{x_0+x_1+x_2+x_3}\lambda(x)\),
the Wilson difference changes to \(8-W\) before the two factors
of \(i\) are included. Thus the entire inserted polynomial obeys

\[
\lambda^TCW\lambda\longmapsto
\lambda^TCW\lambda-16\Sigma.
\tag{4}
\]

Equation (4) is a field mass-reflection identity. The separate
fundamental-link center operation in the conditional-Haar formula
leaves the adjoint Wilson insertion unchanged. The two operations
must not be identified.

For the two independent powers in the paired defect, (4) gives

\[
\begin{aligned}
&(\lambda^TCW\lambda)^k_U(\lambda^TCW\lambda)^l_V\\
&\quad\longmapsto
\sum_{j=0}^{k}\sum_{h=0}^{l}
\binom{k}{j}\binom{l}{h}(-16)^{j+h}
(\lambda^TCW\lambda)^{k-j}_U\Sigma_U^j
(\lambda^TCW\lambda)^{l-h}_V\Sigma_V^h.
\end{aligned}
\tag{5}
\]

The labels \(U,V\) denote the two original complete histories.
Each term retains its own original ordered source coefficient and
all coincident scalar contacts. Both global insertions in (5) have
zero translation character. Consequently the full binomial series
does not convert either neutral bilocal into a forbidden one.
Its Ward variation keeps
\(Q_\xi(\lambda^TCW\lambda)-16Q_\xi\Sigma\), with the full
linear and cubic Wilson contribution. No term is deleted by changing
the source character basis.

The mass reflection still carries the cap to
\([-20737/2592,-20735/2592]\); its fixed mass is \(-4\).
It does not transport an admitted original-source anchor to another
admitted original-source mass. The exact paired defect at mass zero
remains an unevaluated signed original-current quantity unless the
complete signed integral is controlled.

## 3. What a one-sided physical moment certificate must establish

The [complete paired moment calculation](../moment/complete_paired_insertion_haar_moments.md)
retains its four signed complete
electric–magnetic products, both electric boundary pieces, the Wilson
sinh factor, the complementary even Wilson factors, and both full
Haar integrations. Forming those complete products and then resolving
their translation characters keeps the same physical numerator.
Any bound must retain the original divisor \((Z_Nc_2)^2\).

The nonconstant paired-insertion sum excludes only the pair of zero
degrees. Its pure electric contribution cancels after exchanging both
full histories and their insertion degrees in that complete symmetric
sum. It need not vanish for fixed unequal degrees. The remaining
center representation has coefficient \(-1/4\). Ordering the two
retained slab sums doubles that integral. The full polarization into
eight squared moduli multiplies the four-product real brace by
\(-4\), so the final coefficient is exactly

\[
\left(-\frac12\right)\left(\frac12\right)
\cdot2\cdot\left(-\frac14\right)=\frac18.
\]

The first factor is the original zero-mass defect, the second the
complete joint-center identity, and the last factor the inverse of
that signed polarization. This retains the actual same-current
divisor and every original insertion degree. The scalar Wilson
weight on the ordered domain is positive. The two groups of four
complete squared moduli have not been ordered by an evaluated
physical estimate; their identical diagonal terms cancel, leaving
the full signed interference. This is not a certified one-sided
anchor.

The full finite axial series in the paired moment calculation gives
signs \(+1,-1,-1,+1\) for, respectively, the complete electric
gamma-zero, electric ordinary, magnetic ordinary and magnetic
gamma-zero readouts. The two electric–magnetic products therefore
have nonconstant-series factors

\[
(+1)(-1)-1=-2,
\qquad
(-1)(+1)-1=-2.
\]

The same equalities hold in the second history and on singular
charts. Thus coherent summation of all insertion degrees returns
minus twice each original signed product; it creates no independent
positive source data. Equation (5) of the paired moment calculation
is an exact decomposition, not a proposal to estimate separate
insertion degrees before this full coherent summation.

The preceding symmetric enclosure, even though it is a valid bound
for the complete interacting law, does not establish a sign. Its
current lower bound can normalize a subsequently computed signed
moment; it does not determine that moment's orientation. The scalar
Wilson sinh has a sign, but the fully retained source brace also has
a sign. Neither translation neutrality nor positivity of the scalar
weight establishes their signed interference.

For a one-sided argument, a complete signed first moment or the
corresponding oriented second moments must be controlled at the
actual current scale. A lower-bound formula whose right side still
contains unevaluated source moments is an exact conditional
inequality, not a numerical positive margin. Polarizing into two
positive squares does not certify which integrated square is larger.
Likewise, writing a positive-part mean minus a negative-part mean
does not evaluate either one. All remaining source-weighted Haar
contractions must be included in any claimed sign certificate.

The original point-probe polynomial at a fixed gauge field is not
itself invariant under translating that gauge field. The neutral
bilocals in (3) arise by the exact translation change of variables
under the full Haar integral, with the probe's Fourier inversion
retained. The conditional-center weight is separately invariant
under each history's spatial translations, so the same integrated
selection rule applies there. No pointwise invariance of the
unaveraged point probe is assumed.

The fixed disjoint temporal-staple batch has starting spatial
coordinate sum zero modulo three; it is not invariant under every
spatial translation. Its exact conditional finite sign sums commute
with the two-slice center change because the unmarked stars remain
unchanged. For a spatial translation the batch and all source data
must be carried together, or selection is applied only after the
full remaining Haar integration. No stronger conditional translation
symmetry is assumed. If a source or Ward contact enlarges the
support, its complete source-weighted conditional sign sum must
be formed before squaring; the old unmarked-source invariance is
not applied without checking that contact's support.

The original source coefficient is a globally defined Pfaffian
polynomial. Its full insertion series and every induced contact
remain valid on singular charts. A pointwise inverse, a bare source,
an absolute Pfaffian measure, or a single selected momentum sector
does not replace that polynomial. The weighted mixed term remains
if the character remainder is used; unweighted Haar cancellation
does not remove it. The original character cutoff is unchanged.

An exact zero of the full numerator at an admitted mass would supply
an anchor. A sufficiently precise signed enclosure, or a narrow
interval crossing zero combined with sufficiently signed transport,
can also support the original bracket route. A strictly nonzero
anchor is not a new acceptance requirement. The full two-mass
Pfaffian/resolvent identity retains both the density difference and
propagated scalar insertion, together with the difference of actual
current divisors; it does not supply an anchor by itself.

## 4. Same-mass determinant and original residual alternative

Here \(W\) now denotes the inherited discrete current Wronskian,
distinct from the Wilson difference in (4). The original
\(G_+=-\partial_0^cc_2\), complete electric derivative norm
\(A\), and signed electric–magnetic derivative cross \(C\)
retain their inherited definitions. At the same actual mass,

\[
\begin{aligned}
W&=c_1\partial_0^cc_1-c_2\partial_0^cc_2>0,\\
\delta&=\frac{W(A+C)}{G_+}
       +\frac{c_1P}{Z_N^2G_+},\\
P=0&\quad\Longrightarrow\quad
\frac{\widehat\delta}{(Z_Nc_2)^2}
=\frac{W}{c_2^2}\frac{A+C}{G_+}.
\end{aligned}
\tag{6}
\]

A numerator zero needs a certified nonzero complete electric mean
and a margin for the whole normalized expression in (6). Either
electric-mean sign is admissible. Strict Wronskian positivity, a
positive electric norm alone, or an estimate on a hypothetical zero
set does not construct that mass or certify the requested margin.
No stronger positive-cross condition is imposed.

The original alternative remains admissible regular masses with

\[
\widehat\delta_N(m_N)\ne0,
\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\tag{7}
\]

All original construction, cutoff-family, precision, mass-domain,
coupling, prescribed output-coupling and effective selection clauses
remain. A removable common zero is usable only with the original
relative vanishing-order and nearby regular prescription; its ratio
is not defined by declaring an unexamined zero over zero admissible.
No fixed cap endpoints, unique root, positive mass slope, transfer
gap or stronger convergence rate is added.

At an actual numerator zero the gamma-zero-weighted history term
still contains

\[
(\lambda_{r_2}-\lambda_{s_2})^2
-(\lambda_{r_1}-\lambda_{s_1})^2
\tag{8}
\]

with both original histories and thermal arcs. The unweighted
\(P=0\) relation does not cancel this differently weighted term.
Character selection fixes momentum balance; it does not identify
the transfer eigenvalues in the two independent histories.

The finite translation identities extend exactly to every admitted
period, with their even/odd qualifications. A fixed-cutoff signed
moment computation would still require the full original uniform
regulator and selection obligations. The previous growing modulus
bound gives no such signed extension. B08.3.3, B08.3.4 and B08.3.5
remain open unless the complete original physical criterion is
proved. The reviewed value is \(1011/25=40.44\); this scope note
does not establish \(809/20=40.45\). Direct Ward, the canonical
ledger and all original acceptance criteria are unchanged.

## Pinned complete sources

The whole-file provenance registry identifies the original condition,
complete current, full zero-mass paired insertion, original and
staggered mass reflection, exact conditional-Haar numerator, complete
actual-current normalization, full source transport, conditional
covariance and momentum decomposition, and unchanged canonical
acceptance. No historical source is rewritten or copied into this
packet. This record and its reviews are internal AI work, without
external human or proof-assistant certification.
