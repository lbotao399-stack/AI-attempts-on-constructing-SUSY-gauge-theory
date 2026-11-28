# Symmetric form of the complete differentiated electric remainder

29 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/electric_estimate.
Task `cliff40-15`, Issue 149, PR 166; original Wilson--Majorana B08.3.
Input commit: `5adae318448dc7b80b2eb4d7273e38c138725f3f`.

The standalone density-derivative block in the scalar-absorbed electric
equation cancels against the antisymmetric part of its color-epsilon
block. Their complete sum has a symmetric first-derivative form. This
gives a form estimate for the actual differentiated source with all
coherent and cubic coefficients retained. It does not compare that
source with the original propagated complete current.

## 1. Exact cancellation, with the original signs

Use the original outgoing and incoming bonds
`e=(x,i)` and `b=(x-e_i,i)`, and the complete source
`vF_kappa[lambda^j(x)]`. All formulas hold with the original free
four-spinor output. The skew generators obey [1, equation (3);
2, equations (5)--(7)]

\[
[L_e^k,L_e^\ell]=-\epsilon_{k\ell p}L_e^p,\qquad
[R_b^k,R_b^\ell]=+\epsilon_{k\ell p}R_b^p.
\tag{1}
\]

The repeated color index p is summed in (1). Antisymmetry and the
Jacobi identity therefore give, for each fixed original color j,

\[
\begin{aligned}
\sum_{k,\ell}\epsilon_{k\ell j}
[L_e^\ell,[L_e^k,vF_\kappa[\lambda^j(x)]]]
&=[L_e^j,vF_\kappa[\lambda^j(x)]],\\
\sum_{k,\ell}\epsilon_{k\ell j}
[R_b^\ell,[R_b^k,vF_\kappa[\lambda^j(x)]]]
&=-[R_b^j,vF_\kappa[\lambda^j(x)]].
\end{aligned}
\tag{2}
\]

For example the first double commutator is one half the contraction
of `[[L_e^ell,L_e^k],vF_kappa[lambda^j]]`.
Its coefficient is
`(1/2) sum_(k,ell) epsilon_(k ell j) epsilon_(k ell p)=delta_(jp)`.
Every derivative of the full source is included.

Expanding the anticommutators, without commuting a source through a
derivative, now proves

\[
\boxed{\begin{aligned}
&\sum_j[L_e^j+R_b^j,vF_\kappa[\lambda^j(x)]]\\
&\quad+2\sum_{j,k,\ell}\epsilon_{k\ell j}
\Bigl([L_e^k,vF_\kappa[\lambda^j(x)]]L_e^\ell
-[R_b^k,vF_\kappa[\lambda^j(x)]]R_b^\ell\Bigr)\\
&=\sum_{j,k,\ell}\epsilon_{k\ell j}
\Bigl(\{L_e^\ell,[L_e^k,vF_\kappa[\lambda^j(x)]]\}
-\{R_b^\ell,[R_b^k,vF_\kappa[\lambda^j(x)]]\}\Bigr).
\end{aligned}}
\tag{3}
\]

The standalone commutators cancel exactly. Equation (3) is an
identity on arbitrary complete smooth gauge/Fock sections. It
requires neither a fermion equation of motion nor a gauge condition.

## 2. The whole remaining two-step source

Retain the original normalization

\[
M_g=(vF_\kappa)^{1/2},\qquad
T=(2\kappa)^{-6N^3}M_gKM_g,\qquad
\kappa=\frac1{2(m+4)}.
\tag{4}
\]

In [1, equation (3)], the complete leading link commutator and the
positive factor `I_2(beta)/I_1(beta)+1/beta` stay unchanged.
Its entire remaining two-step source, with all four centered-score
orders displayed, is exactly

\[
\begin{aligned}
&\frac{(2\kappa)^{-12N^3}}{\beta^2}M_gK
\sum_{x,i,j,k,\ell}\gamma_0\gamma_i\epsilon_{k\ell j}
\Bigl(
\{L_e^\ell,[L_e^k,vF_\kappa[\lambda^j(x)]]\}
-\{R_b^\ell,[R_b^k,vF_\kappa[\lambda^j(x)]]\}
\Bigr)KM_g\\
&-\frac{(2\kappa)^{-12N^3}}\beta M_g
\sum_{x,i,j}\gamma_0\gamma_i
\Bigl[
\bigl(\partial_\beta^{(e)}K-(\partial_\beta\log\lambda_0)K\bigr)
vF_\kappa[\lambda^j(x)]L_e^jK\\
&\hspace{30mm}
+L_e^jK vF_\kappa[\lambda^j(x)]
\bigl(\partial_\beta^{(e)}K-(\partial_\beta\log\lambda_0)K\bigr)\\
&\hspace{30mm}
+\bigl(\partial_\beta^{(b)}K-(\partial_\beta\log\lambda_0)K\bigr)
vF_\kappa[\lambda^j(x)]R_b^jK\\
&\hspace{30mm}
+R_b^jK vF_\kappa[\lambda^j(x)]
\bigl(\partial_\beta^{(b)}K-(\partial_\beta\log\lambda_0)K\bigr)
\Bigr]M_g,
\qquad
\lambda_0=\frac{2e^{-\beta}I_1(\beta)}\beta .
\end{aligned}
\tag{5}
\]

Only (3) has been substituted. In particular no centered score,
density derivative, coherent row, cubic coefficient or physical
normalization has been deleted. The exact original temporal
difference still acts on this whole two-step source when forming
the four-step mark.

## 3. Both complete differentiated coherent rows

The original canonical annihilation row has source `c vF_kappa`;
its creator row has source `vF_kappa c^dagger`, with the original
two-spinor antisymmetric tensor in the Majorana dictionary.
For any one original left or right Haar generator D, the exact
congruences are

\[
\boxed{\begin{aligned}
&M_g^{-1}[D,c\,vF_\kappa]M_g^{-1}\\
&\quad=
(F_\kappa^{-1/2}cF_\kappa^{1/2})
\Bigl[(D\log v)I+
F_\kappa^{-1/2}[D,F_\kappa]F_\kappa^{-1/2}\Bigr],\\
&M_g^{-1}[D,vF_\kappa c^\dagger]M_g^{-1}\\
&\quad=
\Bigl[(D\log v)I+
F_\kappa^{-1/2}[D,F_\kappa]F_\kappa^{-1/2}\Bigr]
(F_\kappa^{1/2}c^\dagger F_\kappa^{-1/2}).
\end{aligned}}
\tag{6}
\]

The canonical c does not depend on the gauge coordinate, so (6)
follows by ordinary multiplication. It does not multiply separately
mapped coincident Grassmann fields. The entire quadratic density
tangent, including its full Fock scalar, occurs inside the brackets.
Its product with the linear row retains its induced cubic terms.

The inherited one-bond estimates [3, equation (2); 4, equations
(16), (22); 5, equation (17)] are

\[
|D\log v|\le2\beta,\qquad
\|F_\kappa^{-1/2}[D,F_\kappa]F_\kappa^{-1/2}\|
\le\frac6{1+m},\qquad
\|F_\kappa^{-1/2}cF_\kappa^{1/2}\|
=\|F_\kappa^{1/2}c^\dagger F_\kappa^{-1/2}\|
\le\frac1{\sqrt{1+m}}.
\tag{7}
\]

Thus each original spinor row in (6) has norm at most

\[
\frac{2\beta+6/(1+m)}{\sqrt{1+m}}.
\tag{8}
\]

The norm of the complete four-output column is at most twice (8).
For the original signed cap and `beta>=4`,

\[
\frac1{1+m}<\frac{26}{25},\qquad
\frac1{\sqrt{1+m}}<\frac{26}{25},
\]

\[
\frac{2\beta+6/(1+m)}{\sqrt{1+m}}
<
\frac{26}{25}\left(2+\frac{39}{25}\right)\beta
=\frac{2314}{625}\beta<4\beta.
\tag{9}
\]

Consequently the entire differentiated four-output column in (6)
has norm less than `8 beta`, uniformly in every original gauge
configuration and every original Fock occupation.

## 4. A full first-Haar form estimate

For a single original bond, the complete connection proof [5,
equations (10), (16)] is homogeneous in its differentiated density
tangent. Its one-bond bound therefore is

\[
\left\|
F_\kappa^{-1/2}[D,F_\kappa^{1/2}]
-[D,F_\kappa^{1/2}]F_\kappa^{-1/2}
\right\|
\le\frac{3\log[16(m+7)]}{1+m}.
\tag{10}
\]

The two-bond bound in [5] has twice this right side; (7) supplies
the single-bond tangent used in (10). This does not infer a bound
for one summand from the norm of their sum. It applies the same
linear tangent estimate directly to that one bond.

Adding (10) to the symmetric density tangent in (7) and dividing
by two gives

\[
\left\|F_\kappa^{-1/2}[D,F_\kappa^{1/2}]\right\|
\le\frac{3+\frac32\log[16(m+7)]}{1+m}<11.
\tag{11}
\]

Indeed `16(m+7)<=18145/162<(8/3)^5<e^5` on the cap, and

\[
\frac{21}{2}\frac{2592}{2591}
=\frac{27216}{2591}<11.
\tag{12}
\]

To see why no second derivative needs a separate norm, expand the
actual complete source congruence as differential operators:

\[
\begin{aligned}
&M_g^{-1}\{L_e^\ell,[L_e^k,vF_\kappa[\lambda^j(x)]]\}M_g^{-1}\\
&=\{L_e^\ell,M_g^{-1}[L_e^k,vF_\kappa[\lambda^j(x)]]M_g^{-1}\}\\
&\quad+\bigl(F_\kappa^{-1/2}[L_e^\ell,F_\kappa^{1/2}]\bigr)
M_g^{-1}[L_e^k,vF_\kappa[\lambda^j(x)]]M_g^{-1}\\
&\quad-M_g^{-1}[L_e^k,vF_\kappa[\lambda^j(x)]]M_g^{-1}
\bigl([L_e^\ell,F_\kappa^{1/2}]F_\kappa^{-1/2}\bigr).
\end{aligned}
\tag{13}
\]

The same identity holds for the incoming right generators. The two
scalar terms `(L_e^ell log v)I/2` from differentiating the square
roots of v cancel exactly in (13). Its displayed fermion tangents
have norms less than eleven by (11). For two smooth full vectors,
integration by parts on the complete compact Haar measure gives

\[
\begin{aligned}
&\langle f,\{L_e^\ell,
M_g^{-1}[L_e^k,vF_\kappa[\lambda^j(x)]]M_g^{-1}\}h\rangle\\
&=-\langle L_e^\ell f,
M_g^{-1}[L_e^k,vF_\kappa[\lambda^j(x)]]M_g^{-1}h\rangle\\
&\quad+\langle f,
M_g^{-1}[L_e^k,vF_\kappa[\lambda^j(x)]]M_g^{-1}L_e^\ell h\rangle.
\end{aligned}
\tag{14}
\]

This is the actual anticommutator as a form, including the
derivative of the complete normalized coefficient. It does not
discard that derivative.

In the following bound f has the complete four output spinor
entries and h is a full input vector. The generators act on every
output of f. Equations (6), (9), and (11)--(14) prove

\[
\boxed{\begin{aligned}
&\left|
\left\langle f,
\frac1{\beta^2}\sum_{x,i,j,k,\ell}
\gamma_0\gamma_i\epsilon_{k\ell j}
M_g^{-1}
\Bigl(
\{L_e^\ell,[L_e^k,vF_\kappa[\lambda^j(x)]]\}
-\{R_b^\ell,[R_b^k,vF_\kappa[\lambda^j(x)]]\}
\Bigr)
M_g^{-1}h
\right\rangle\right|\\
&\le\frac{48\sqrt2\,N^{3/2}}\beta
\Bigg[
\left(\sum_{e,j}
\bigl(\|L_e^jf\|^2+\|R_e^jf\|^2\bigr)\right)^{1/2}\|h\|\\
&\hspace{39mm}
+\|f\|
\left(\sum_{e,j}
\bigl(\|L_e^jh\|^2+\|R_e^jh\|^2\bigr)\right)^{1/2}
\Bigg]
+\frac{6336N^3}\beta\|f\|\|h\|.
\end{aligned}}
\tag{15}
\]

All spatial bonds and all three generator directions occur in these
graph sums. The constants can be counted directly. For each fixed
generator direction ell there are two nonzero pairs (j,k) in the
epsilon sum. There are `18N^3` left/right one-bond generators.
The derivative coefficient is therefore

\[
\frac{8\beta}{\beta^2}\,2\sqrt{18N^3}
=\frac{48\sqrt2\,N^{3/2}}\beta.
\]

There are `36N^3` nonzero signed source terms. Their bounded
connection coefficient is

\[
\frac{36N^3}{\beta^2}\,(2\cdot11)\,(8\beta)
=\frac{6336N^3}\beta.
\tag{16}
\]

The gamma matrices and the original creation-row spinor tensor are
unitary; their insertion changes none of these full-column norms.

The first line of (5) is exactly T times the middle operator in
(15) times T. This follows from (4) by ordinary multiplication;
no inverse transfer has been introduced. The estimate initially
holds on smooth complete sections and extends to the indicated
first-Haar form domains by closure. Colored intermediate outputs
are measured in the complete kinematic space. Only the fully
contracted physical mark is subsequently placed in the original
physical thermal trace.

## 5. What this estimate does and does not supply

Equation (15) bounds the actual entire differentiated-density and
epsilon source, after their exact cancellation. It requires no
unproved norm of its second derivative and retains all induced cubic
coefficients. The four centered-score terms in (5) are still
separate, with their exact orders unchanged.

The graph form in (15) does not divide by the original current
signal. In particular it does not establish the norm of (5)
relative to `N^3 Z_N c_2(t)`. Nor does it identify derivatives in
two different polar presentations. Exact transport of a complete
middle insertion with its transfer boundary factors must be
performed before using a graph estimate in another presentation.

Along `beta=4 log N`, the constants in (15) become

\[
\frac{12\sqrt2\,N^{3/2}}{\log N},
\qquad
\frac{1584N^3}{\log N}.
\tag{17}
\]

These are not smallness estimates after spatial summation. They
cannot establish the required signs at either fixed mass endpoint
by themselves. No endpoint sign, tuned mass, original Ward-mass
limit or score increment is asserted.

## Sources and verification

Every source below was fetched from the immutable input commit
and compared byte for byte with the local file. The complete
registry, including Git blob SHA-1, SHA-256 and byte count, is
`source_registry.json`.

1. `b08_current_comparison_20261128/exact_electric_scalar_absorption.md`,
   equation (3): complete scalar-absorbed electric equation.
2. `b08_actual_admissibility_20261128/ward/full_source_ward_haar_algebra.md`,
   equations (5)--(7): the original opposite Haar signs.
3. `b08_complete_current_energy_20261128/current/local_haar_current_transport.md`,
   equation (2): complete single-bond density tangent.
4. `b08_running_domain/response/polynomial_full_current_response.md`,
   equations (14)--(16), (22): canonical coherent orders, gauge
   density derivatives, complete Fock density tangent.
5. `b08_actual_admissibility_20261128/connection/concurrent_complete_fermion_connection_bound.md`,
   equations (10), (16)--(17): full quadratic commutator estimate,
   connection integral and original half-row norms.

All paths are under `n1/research/cliff40_20261126/15/`.
The finite checker supports the exact algebra and rational constants;
the all-mode form statement is the proof above. No physical integral,
finite-dimensional replacement of the model, or Lean proof is claimed.

**Signed:** ChatGPT, GPT-6 Astra Pro, /root/electric_estimate.
