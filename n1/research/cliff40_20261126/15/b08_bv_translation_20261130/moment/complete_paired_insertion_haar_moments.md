# Complete paired-insertion Haar moments and the missing one-sided sign

30 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/one_sided_haar`.
Input PR #239: `ad7f44f74b498d4f825d7c48bc909ede3d567cd9`;
tree `406608ae57689d37212ab279fb86d2860363c2db`.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.

**Result:** the complete nonconstant paired Wilson insertion has the
exact positive-weight moment difference (5). The four original signed
electric–magnetic products remain. Neither of its two complete moments
has been certified to dominate the other at the actual current scale.
Thus this calculation identifies the missing physical signed pairing;
it does not establish a one-sided anchor, numerator endpoint, determinant
margin or admissible small-ratio sequence. It adds zero primary method
groups, zero diagnostic groups and zero completion credit. In particular,
the preceding symmetric enclosure is not reclassified as a signed bound.

## 1. Original sources, powers and denominator

Keep the exact family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N,\qquad
J=\lceil64\log N\rceil-2.
\tag{1}
\]

The candidate anchor considered here is the admissible mass zero.
A hatted source with arguments \((U,0)\) is its complete oriented
Berezin coefficient at fixed gauge history, including the displayed
Wilson insertion. A hat without a gauge argument includes the original
Wilson-weighted Haar integral. The [original source definitions][ward]
and [condition][condition] are unchanged. In particular,
\(\widehat c_2(0)=Z_N(0)c_2(0)>0\),
\(\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G)\), and
\(\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G)\).
Every source below retains its complete spinor contraction and probe
\(\chi(0)\). The existing time label includes the complete spatial sum:

\[
(\partial_0^c\chi^E)_t
=\frac12\sum_{\vec x}
[\chi^E(t+1,\vec x)-\chi^E(t-1,\vec x)],\qquad
(\partial_0^c\chi^B)_t
=\frac12\sum_{\vec x}
[\chi^B(t+1,\vec x)-\chi^B(t-1,\vec x)].
\tag{2}
\]

Here \(W\) is the original Wilson difference in \(D_W=K+W+m\).
The power \((\lambda^TCW\lambda)^k\) is the whole Grassmann polynomial,
with its complete lattice sum; it is not a positive scalar density.
The original Pfaffian and all ordered insertion coefficients remain
polynomials on every singular chart. No separate inverse estimate is
used in this note.

Equation (11) of the [zero-mass insertion audit][reflection] retains
every pair \(0\le k,l\le6N^4-1\), except \(k=l=0\), with coefficient
\(1/(k!l!)\). Its integrand initially has
\(\widehat s_2^{\vphantom1}\widehat\tau_1^{\vphantom1}
-\widehat s_1^{\vphantom1}\widehat\tau_2^{\vphantom1}\), with the full
power in each factor. Use the full linear identities
\(S_0=\gamma_0(\chi^B-\chi^E)\) and
\(T_0=\gamma_0\chi^E\).
The pure electric terms cancel after exchanging **both** complete
histories and their insertion degrees in the symmetric double sum.
For instance, the summed integral of

\[
\begin{aligned}
&\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)\\
&\quad-
\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)
\end{aligned}
\]

is zero by \((U,k)\leftrightarrow(V,l)\).
This is an exchange of complete scalar integrals, not a termwise
vanishing claim for fixed unequal \(k,l\), a translation selection
rule, or an identification of the two histories.

## 2. Exact inserted conditional-Haar formula

The [complete center operation][center] changes all spatial links at
\(t-1,t+1\) by \(-I_2\). It leaves the adjoint Wilson matrix and
\(\lambda^TCW\lambda\) unchanged in every power. The electric
sources in (2) are odd and the magnetic sources are even under this
operation. Consequently the complete four-center orbit and the history
exchange apply to the nonconstant paired-insertion sum without changing
any coefficient. Write \(x_p(U)=\operatorname{tr}_{\mathbf2}(U_p)/2\),
as in the original Wilson weight. The result is

\[
\begin{aligned}
\frac{P(0)}{[Z_N(0)c_2(0)]^2}
={}&-\frac1{4[Z_N(0)c_2(0)]^2}
\sum_{\substack{0\le k,l\le6N^4-1\\k+l\ge1}}\frac1{k!l!}
\int dU\,dV\\
&\times\exp\!\left[-\beta_N\left(12N^4-
\sum_{p\notin\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)+x_p(V)]\right)\right]\\
&\times\sinh\!\left(\beta_N
\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)-x_p(V)]\right)\\
&\times\Big\{
\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
\widehat{\ell_1((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)\\
&\qquad-
\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
\widehat{\ell_2((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)\\
&\qquad-
\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)
\widehat{\ell_1((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)\\
&\qquad+
\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)
\widehat{\ell_2((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
\Big\}.
\end{aligned}
\tag{3}
\]

The coefficient is \(-1/4\): the inherited zero-mass defect contributes
\(-1/2\), and its complete joint-center orbit contributes another
\(1/2\). In particular (3) is the inserted defect itself, rather than
the earlier uninserted symmetric enclosure.

After complete translation-invariant Haar integration, each of the four
source products retains the neutral sink/probe character coefficient.
The point-probe polynomial at fixed gauge history need not be invariant
under translation. The [translation calculation][translation] obtains
neutrality by resolving the entire probe with the opposite character,
including for the staggered partner. It removes none of the four
integrated products in (3).

Under \((U,k)\leftrightarrow(V,l)\), the exponential in (3) stays
fixed, the sinh changes sign, and the full source brace changes sign.
Thus the full integrand, after summing the retained pairs, is invariant.
At equal slab sums the sinh is zero exactly. The whole integral is
therefore twice the integral over

\[
\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}x_p(U)
>
\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}x_p(V).
\tag{4}
\]

On this domain the complete scalar Wilson factor is strictly positive.
This exact change of variables includes the reversed domain; it selects
no field sector or physical transition. Both independent Haar histories
and every retained insertion pair remain. The integrated numerator is
real by the original full-source reality theorem, so the real part of
the complete brace may be taken after this exact reduction. No reality
of a fixed-field source coefficient is assumed.

The [exact unmarked selected-staple sign integration][unmarked] is
performed before any squared estimate. The additional Wilson insertion
is adjoint and unchanged by all those central sign changes. Thus the
amplitude-first integration still commutes with (3), retaining its full
even Wilson factors. The displayed full Haar integral is the same
complete nested integral, including this exact first integration; it
does not estimate the unmarked signs as independent squared errors.
For an additional force or Ward-contact insertion, its entire source
coefficient must first be formed. If its support enlarges the marked
set, the full source-weighted conditional sign sum must be taken before
squaring; source invariance for the six original readouts cannot be
assumed for that new contact. The fixed selected batch is covariant
under translation of the batch, rather than invariant under every
spatial translation. Character selection applies after the remaining
complete Haar integration or with that translated batch retained.

## 3. The indispensable complete moments

Complex conjugation in the following formula is ordinary conjugation
of the complete numerical Berezin coefficients. Expanding each squared
modulus cancels its two diagonal terms between the plus and minus
squares. Each difference leaves four times the real part of the
corresponding product. Applying this identity to all four terms of (3)
gives

\[
\begin{aligned}
\frac{P(0)}{[Z_N(0)c_2(0)]^2}
={}&\frac1{8[Z_N(0)c_2(0)]^2}
\sum_{\substack{0\le k,l\le6N^4-1\\k+l\ge1}}\frac1{k!l!}
\int_{\substack{
\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}x_p(U)>
\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}x_p(V)}}
dU\,dV\\
&\times\exp\!\left[-\beta_N\left(12N^4-
\sum_{p\notin\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)+x_p(V)]\right)\right]\\
&\times\sinh\!\left(\beta_N
\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)-x_p(V)]\right)\\
&\times\Bigg\{
\left|
\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
-\overline{\widehat{\ell_1((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)}
\right|^2\\
&\quad+
\left|
\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
+\overline{\widehat{\ell_2((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)}
\right|^2\\
&\quad+
\left|
\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)
+\overline{\widehat{\ell_1((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)}
\right|^2\\
&\quad+
\left|
\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)
-\overline{\widehat{\ell_2((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)}
\right|^2\\
&\quad-
\left|
\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
+\overline{\widehat{\ell_1((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)}
\right|^2\\
&\quad-
\left|
\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
-\overline{\widehat{\ell_2((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)}
\right|^2\\
&\quad-
\left|
\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)
-\overline{\widehat{\ell_1((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)}
\right|^2\\
&\quad-
\left|
\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)
+\overline{\widehat{\ell_2((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)}
\right|^2
\Bigg\}.
\end{aligned}
\tag{5}
\]

The first four integrated squares form a nonnegative complete moment,
and the last four form another. These are post-Berezin algebraic
squares of the actual source coefficients; they do not alter the
physical source or its measure. The original Ward source coefficients
inside every square are retained before squaring. Equation (5) is an
exact algebraic identity only. An estimate of its individual insertion
degrees before coherent summation would lose the complete cancellations
below; no such degreewise estimate is proposed as a physical bound.

Indeed, the full zero-mass axial substitution acts on each electric
and magnetic spinor as \(i\gamma_5\), preserves the oriented Berezin
Jacobian, and gives
\(\gamma_5^TC\gamma_5=C\) and
\(\gamma_5^TC\gamma_0\gamma_5=-C\gamma_0\).
The [complete axial identity][axial] therefore holds even before gauge
integration, with the entire finite series in each source:

\[
\begin{aligned}
&\sum_{k=0}^{6N^4-1}\frac1{k!}
\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
=\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)}(U,0),\\
&\sum_{k=0}^{6N^4-1}\frac1{k!}
\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
=-\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)}(U,0),\\
&\sum_{k=0}^{6N^4-1}\frac1{k!}
\widehat{\ell_1((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
=-\widehat{\ell_1((\partial_0^c\chi^B)_t\chi(0)^T)}(U,0),\\
&\sum_{k=0}^{6N^4-1}\frac1{k!}
\widehat{\ell_2((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
=\widehat{\ell_2((\partial_0^c\chi^B)_t\chi(0)^T)}(U,0).
\end{aligned}
\tag{6}
\]

The same four equalities hold independently in history \(V\).
Multiplying the complete series in the first and third lines gives
minus the original first electric–magnetic product. Multiplying the
second and fourth gives minus the original second product. Exchanging
the histories gives the other two original products with the same
minus sign. Subtracting the constant pair \(k=l=0\) therefore makes
each retained nonconstant double sum exactly **minus twice** its
original uninserted product. This is a full polynomial identity on
singular charts as well. It supplies no numerical value or sign for
that original product.

Thus coherent summation of the entire inserted defect returns the same
unevaluated complete signed center. It is not independent positive
data. Positivity of the Wilson difference at mass zero, even together
with positive coefficients of a vacuum Pfaffian or a diagonal
Hermitian cofactor quadratic form, does not settle this source problem.
The original centered sink is at \(t+1,t-1\), while the complete
probe is at zero; their source coefficient is a separated bilinear,
not such a diagonal form. The gamma-zero readout remains in its
original signed contraction. Differentiating the Wilson coefficient
to produce a power of \(\lambda^TCW\lambda\) also carries one
factor \(-2\) per derivative. Vacuum positivity therefore supplies
no positive measure for those inserted source coefficients.

A positive one-sided anchor from (5) requires a certified lower value
for the first complete moment exceeding a certified upper value for
the second, after division by \(8[Z_N(0)c_2(0)]^2\). The reverse
comparison would certify a negative anchor. Equality of the complete
moments, if proved, would certify an exact zero anchor. None of these
three comparisons is established here.

The diagonal source norms are identical in the two groups. They
cancel algebraically in their difference. Consequently estimating
only those norms supplies no orientation to the remaining four
interference products. Positivity of the Wilson weight, positivity
of a source norm, and neutrality of the two complete bilocals do not
give that missing comparison. Dropping one nonnegative group gives
only an inequality containing an unevaluated opposite moment; it is
not a certified physical value. Replacing both by their absolute
envelopes returns the unsolved symmetric estimate. No such replacement
is made in (5).

The [previous complete Haar enclosure][enclosure] has no evaluated
signed center. Its same-current lower bound remains available as

\[
Z_Nc_2\ge
\frac{\exp[-(2200N-6800)N^3]}
{N^3(4\log N)^{64(N-3)N^3}},
\tag{7}
\]

by the [original normalization proof][normalization]. This positive
denominator bound cannot decide which moment in (5) is larger. At
\(N=36\), every insertion degree through \(10077695\) remains;
there is still no certified signed value of the displayed difference.
An evaluated finite-cutoff difference alone would additionally need
uniform control along the original admissible sequence. Neither a
character-cutoff change nor an absolute Pfaffian measure has been used.

## 4. Staggered partner, contacts and original acceptance

The complete [translation and reflection scope][scope] keeps the
original zero spatial character and its distinct even-period staggered
partner. Their source pairs have respectively the zero relative
momentum and \((\pi,\pi,\pi)\) with the opposite probe momentum;
both complete pairs have total character zero. Each independent history
has its own character condition. The ordinary and gamma-zero readouts
remain in both cases. No equality of the two relative-momentum
responses follows.

The original \(\Sigma=\lambda^TC\lambda/2\) has its complete lattice
sum. Under the even-period field staggering the inserted Wilson
polynomial is \((\lambda^TCW\lambda-16\Sigma)^k\), whose exact
expansion is

\[
(\lambda^TCW\lambda-16\Sigma)^k
=\sum_{j=0}^k\binom{k}{j}(-16)^j
(\lambda^TCW\lambda)^{k-j}\Sigma^j.
\tag{8}
\]

The other independent history retains the corresponding entire
expansion through its own degree \(l\). Replacing (8) by the original
insertion would drop scalar contacts. This field substitution is
distinct from the link-center operation in (3), which leaves the
original Wilson insertion unchanged. For odd periods the reflected
spin structure is also distinct. No reflected functional is substituted
for the original current denominator in (3) or (5).

All Wilson insertion contacts are the complete ones in the
[original axial calculation][axial]:

\[
\begin{aligned}
Q_\xi(\lambda^TCW\lambda)
={}&\frac2g\sum_x\xi_x^TC\gamma(F_x^a)(W\lambda)^a_x\\
&+\frac g2\sum_{x,\mu,a}\xi_x^TC\gamma_\mu\lambda_x^a
\left[\lambda^TC\left(
X_{(x,\mu),a}W+
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}W\right)\lambda\right].
\end{aligned}
\tag{9}
\]

The differentiated power keeps
\(k(\lambda^TCW\lambda)^{k-1}Q_\xi(\lambda^TCW\lambda)\)
and the derivative of the entire original bilocal. The staggered
polynomial keeps
\(k(\lambda^TCW\lambda-16\Sigma)^{k-1}
[Q_\xi(\lambda^TCW\lambda)-16Q_\xi\Sigma]\).
All ordered source, cubic, scalar and coincident higher Pfaffian
contacts remain. The center changes commute with the Haar derivatives;
they do not convert a coincident source coefficient into a product
of separate source maps.

Equations (3)–(5) change no transfer operator. Both thermal arcs,
all states and momenta, the two surviving ordered commutators and the
full density in their sewing remain as in the [complete longitudinal
identity][center]. In particular the factor

\[
e^{-80N^3}
[(\lambda_{r_2}-\lambda_{s_2})^2
 -(\lambda_{r_1}-\lambda_{s_1})^2]
\]

still multiplies its original gamma-zero response and full independent
history weights. No unweighted \(P=0\) relation cancels that term.

The missing estimate is exactly a signed comparison of the two
complete moments in (5), or a different rigorous evaluation of their
same signed interference at the actual current scale. Until it is
supplied, the exact two-mass resolvent identity has no certified anchor
to transport. Even an anchor would still require the original same-mass
endpoint bracket and determinant exclusion at its zeros, or the
original admissible small-ratio sequence. The acceptance record in
[the scope note][scope] states those original alternatives without
strengthening or weakening them. The reviewed value stays
\(1011/25=40.44\); target \(40.45\) is not certified. Direct Ward
and the ledger are unchanged.

The companion provenance record pins the complete imported files in
place. No inherited proof or receipt is edited. No separate diagnostic
verifier or new numerical physical-integral claim is attached to this
zero-group moment audit; the joint translation calculation and its
distinct review carry the packet's finite algebraic verification scope.

[ward]: ../../b08_bv_current_margin_20261129/source/inputs/current_and_ward.md
[condition]: ../../b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[reflection]: ../../b08_bv_anchor_20261130/reflection/complete_mass_reflection_anchor_audit.md
[center]: ../../b08_bv_longitudinal_20261130/haar/complete_joint_center_longitudinal_pairing.md
[enclosure]: ../../b08_bv_anchor_20261130/haar/complete_conditional_haar_anchor_enclosure.md
[normalization]: ../../b08_current_comparison_20261128/temporal/complete_current_absolute_normalization.md
[axial]: ../../b08_bv_electric_origin_20261129/endpoints/complete_mass_reflection_defect.md
[unmarked]: ../../b08_bv_longitudinal_20261130/haar/inputs/complete_vacuum_mean_integration.md
[translation]: ../translation/complete_translation_character_defect.md
[scope]: ../signed/complete_translation_signed_scope.md
