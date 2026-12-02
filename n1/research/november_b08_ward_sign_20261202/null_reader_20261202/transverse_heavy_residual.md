# Complete transverse heavy source in the original Ward weight

Human operator: 李博滔 / Li Botao. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/null_reader_algebra`. The sharper derivative lower bound and its
use of the full reader Gram were contributed by `/root`. Task `cliff40-16`,
Issue [150](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150),
original Wilson–Majorana B08.3.3, existing PR292. Main instructions are
`2bc49aaff6fcbe8e9540c05a3938772989327073`; the input PR292 packet is
`e29f4c008f45ef84958ac43ecf7689e26127646a`.

The subtraction uses the original fully integrated marked inner product,
with one scalar coefficient for the entire source. No
coefficient is chosen separately on individual gauge fields or histories.
Every original gauge variable, Majorana mode, spinor output, contact and
thermal arc remains. The unsubtracted source is recovered by adding back
the displayed exact null term.

**Attribution and new result.** The [November transfer null-reader note][null],
at `c851d09810471aafb3c927d4d61b08db0e80c834`, already proves the exact null
direction, the weighted quotient norm and an ordinary-metric alternative.
Those are inherited. The new calculation here retains the complete electric
Schur determinant in the transverse square, proves the sharper derivative
lower bound, extends the criterion to a nonzero semidefinite Ward weight,
and computes the actual original-current Gram of every permitted transverse
source. The resulting negative-sign criterion is exact and conditional;
its physical transverse-residual estimate remains unproved.

## 1. Original domain and readers

Work at the requested negative face and separation:

\[
 m=-\frac12,\qquad 3\mid N,\qquad N\ge36,
 \qquad t=N/3,\qquad\beta\ge1.
 \tag{1}
\]

The original two-arc form is the complete physical trace

\[
 \langle\Phi,\Psi\rangle_t
 =\frac1{N^3Z_N}\sum_a\operatorname{Tr}_{\rm phys}
 [T^{N-t-2}T_{\Phi_a}^{\dagger}T^{t-2}T_{\Psi_a}].
 \tag{2}
\]

It is conjugate-linear in its first entry. The norm in this note is the
norm of (2). All symbols retain their meanings in the [four-reader theorem][gram]
and [complete original residual identity][residual]. In particular,

\[
\begin{aligned}
 \chi&=\chi^E+\chi^B,\qquad
 c_2=\langle\chi,\chi\rangle_t,\qquad
 c_1=\langle\chi,\gamma_0\chi\rangle_t,\\
 G_+&=-\partial_0^c c_2,\qquad
 W=c_1\partial_0^c c_1-c_2\partial_0^c c_2
   =G_+c_2+(\partial_0^c c_1)c_1.
\end{aligned}
\tag{3}
\]

The matrices `G` and `H` remain the original two-by-two electric/magnetic
Gram and the same Gram with `gamma_0` on the second source, respectively.
They are defined in [gram], (15). The scalar `G_+` in (3) is distinct from
that matrix `G`. The new note does not rename either.

The actual source theorem gives

\[
 G+H\succeq e^{-2640N^4}\beta^{-80N^4}I_2,
 \qquad
 G-H\succeq e^{-2640N^4}\beta^{-80N^4}I_2,
 \qquad c_2>|c_1|.
 \tag{4}
\]

The centered marked derivative is selfadjoint in (2), with its original
real ordered-transfer multiplier; it commutes with the output `gamma_0`.
Its complete current domain follows from the three current traces at
`t`, `t-2`, `t+2`, whose smallest arc exponent is at least eight. These
facts, the hopping value `kappa=1/7`, and the native signs are proved in
[residual], Section 6. No bounded inverse of the transfer is introduced.

For the positive-weight comparisons below assume

\[
 G_+\ge|\partial_0^c c_1|,\qquad G_+>0.
 \tag{5}
\]

This is an explicit physical premise; it has not been proved here at
`beta=4 log N`. The matrix `G_+ I+(partial_0^c c_1) gamma_0` is then
positive semidefinite and its square root acts on the entire spinor.
It is positive definite under strict inequality in (5). By (3)–(4),

\[
 W\ge G_+(c_2-|c_1|)>0.
 \tag{6}
\]

Thus the scalar denominator used below is positive even at equality
in the first part of (5).

## 2. The inherited exact null subtraction, with its full complex coefficient

The original reader identity gives the complex equality

\[
\begin{aligned}
&\left\langle\partial_0^c\chi,
  [G_+I+(\partial_0^c c_1)\gamma_0]\gamma_0\chi\right\rangle_t\\
&\hspace{2em}=G_+(\partial_0^c c_1)
                 +(\partial_0^c c_1)(-G_+)=0.
\end{aligned}
\tag{7}
\]

It is not only the real part which vanishes. For any complete source
`Phi`, the null subtraction is consequently

\[
 \Phi_a-
 \frac{\langle\gamma_0\chi,
         [G_+I+(\partial_0^c c_1)\gamma_0]\Phi\rangle_t}{W}
 (\gamma_0\chi)_a.
 \tag{8}
\]

The full complex pairing belongs in this coefficient. Replacing its
absolute square by the square of its real part gives the weaker real-space
subtraction and is not the same operation. Formula (8) is in the same
original marked space and normalization as (2). In the semidefinite case
it is the orthogonal subtraction in the seminorm quotient; (6) makes
the displayed coefficient well-defined. Direct expansion gives

\[
\begin{aligned}
&\left\|[G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}
 \left[\Phi-
  \frac{\langle\gamma_0\chi,
    [G_+I+(\partial_0^c c_1)\gamma_0]\Phi\rangle_t}{W}
       \gamma_0\chi\right]\right\|_t^2\\
&\quad=\left\|[G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}\Phi\right\|_t^2
 -\frac{\left|\langle\gamma_0\chi,
       [G_+I+(\partial_0^c c_1)\gamma_0]\Phi\rangle_t\right|^2}{W}.
\end{aligned}
\tag{9}
\]

These null and quotient identities are inherited from [null]. The present
use retains the complete complex source family supplied by [gram].

For the literal full heavy source
`partial_0^c chi+(3/4) gamma_0(chi^E-chi^B)`, (7) makes its subtraction
particularly explicit:

\[
\boxed{
 (\partial_0^c\chi)_a+
 \frac32\gamma_{0,ab}
 \left[\chi^E_b-
 \frac{\langle\chi,[G_+I+(\partial_0^c c_1)\gamma_0]\chi^E\rangle_t}{W}
 \chi_b\right].}
 \tag{10}
\]

Indeed the removed coefficient is exactly
`(3/2)<chi,[G_+I+(partial_0^c c_1)gamma_0]chi^E>_t/W-3/4`.
The internal differentiated-density, cubic, spatial and transported-curvature
terms are those of the complete [native heavy identity][heavy]. Equation
(10) is a rearrangement of their sum, not a termwise replacement by an
electric current. Every term and contact is still required to evaluate or
bound the left side. The coefficient in (10) is one integrated scalar,
independent of the fields being integrated; the two Ward histories remain
independent.

## 3. New exact electric determinant in the transverse square

The weighted two-current Gram is exactly

\[
 G_+G+(\partial_0^c c_1)H.
 \tag{11}
\]

Since `chi=chi^E+chi^B`, its ordinary two-by-two determinant gives the
full complex identity

\[
\begin{aligned}
&W\langle\chi^E,[G_+I+(\partial_0^c c_1)\gamma_0]\chi^E\rangle_t
 -\left|\langle\chi,[G_+I+(\partial_0^c c_1)\gamma_0]\chi^E\rangle_t\right|^2\\
&\hspace{4em}=\det\big[G_+G+(\partial_0^c c_1)H\big].
\end{aligned}
\tag{12}
\]

This includes the imaginary part of the mixed electric/magnetic entry.
In particular the exact squared norm of the electric expression in square
brackets in (10), in the same weight, is the determinant in (12) divided
by `W`.

The original mixed Ward reading also satisfies

\[
 \operatorname{Re}\left\langle\partial_0^c\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]\gamma_0\chi^E\right\rangle_t
 =\frac{P}{Z_N^2}.
 \tag{13}
\]

Expanding the entire square of (10), using (7), (12), and (13), proves
the new exact identity

\[
\boxed{\begin{aligned}
&\left\|[G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}
 \left[\partial_0^c\chi+\frac32\gamma_0
 \left(\chi^E-
 \frac{\langle\chi,[G_+I+(\partial_0^c c_1)\gamma_0]\chi^E\rangle_t}{W}
 \chi\right)\right]\right\|_t^2\\
&\quad=\left\|[G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}
                       \partial_0^c\chi\right\|_t^2
       +3\frac{P}{Z_N^2}
       +\frac94\frac{\det[G_+G+(\partial_0^c c_1)H]}{W}.
\end{aligned}}
\tag{14}
\]

Thus the numerator is negative exactly when the transverse square in (14)
is less than the sum of its derivative square and positive electric
determinant term. Merely comparing that transverse square with the derivative
square loses the last term. Formula (14) does not assume that an electric
coefficient or an individual gauge history has a fixed sign.

There is also a strictly positive quantitative original-source lower bound
for the last term. By (4)–(5),

\[
\begin{aligned}
 G_+G+(\partial_0^c c_1)H
 &={G_++\partial_0^c c_1\over2}(G+H)
   +{G_+-\partial_0^c c_1\over2}(G-H)\\
 &\succeq G_+e^{-2640N^4}\beta^{-80N^4}I_2.
\end{aligned}
\tag{15}
\]

Both coefficients in the first line are nonnegative, including at the
semidefinite boundary. Subtracting any scalar multiple of `chi` from
`chi^E` has coefficient norm squared `|1-z|^2+|z|^2>=1/2`. Minimizing
its complete physical squared norm over that scalar, and using (12), gives

\[
\boxed{
 \frac{\det[G_+G+(\partial_0^c c_1)H]}{W}
 \ge\frac{G_+}{2}e^{-2640N^4}\beta^{-80N^4}>0.}
 \tag{16}
\]

The scalar in this elementary minimization is not a new physical source
prescription. The actual minimizing coefficient is already the displayed
integrated coefficient in (10). The bound (16) uses the complete source
plane; it does not replace the original current denominator by a diagonal
sum.

## 4. New derivative lower bound after the same null subtraction

The two original current/null pairings are

\[
\begin{aligned}
 \langle\chi,[G_+I+(\partial_0^c c_1)\gamma_0]\gamma_0\chi\rangle_t
 &=G_+c_1+(\partial_0^c c_1)c_2,\\
 \langle\chi,[G_+I+(\partial_0^c c_1)\gamma_0]\partial_0^c\chi\rangle_t
 &=-[G_+^2-(\partial_0^c c_1)^2].
\end{aligned}
\tag{17}
\]

All quantities in (17) are real. Subtract the null component from the
test current itself. Its weighted squared norm becomes exactly

\[
\begin{aligned}
 W-\frac{[G_+c_1+(\partial_0^c c_1)c_2]^2}{W}
 &=\frac{[G_+^2-(\partial_0^c c_1)^2](c_2^2-c_1^2)}{W}.
\end{aligned}
\tag{18}
\]

Its pairing with `partial_0^c chi` is still the second line of (17), by
(7). Under strict inequality in (5), Cauchy–Schwarz therefore proves

\[
\boxed{
 \left\|[G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}
          \partial_0^c\chi\right\|_t^2
 \ge\frac{[G_+^2-(\partial_0^c c_1)^2]W}{c_2^2-c_1^2}.}
 \tag{19}
\]

At equality in (5), the right side of (19) is zero, so the same inequality
holds directly by positivity; no division by a zero gap or continuity
assumption is made. The denominator `c_2^2-c_1^2` is strictly positive by
(4). This is at least the previous bound
`[G_+^2-(partial_0^c c_1)^2]^2/W`, because (18) is at most `W`.
The improvement is strict whenever the first pairing in (17) is nonzero
and the slope inequality is strict.

The derivative square can alternatively be retained exactly. Its value is

\[
\begin{aligned}
\frac14\{&G_+[c_2(t+2)+c_2(t-2)-2c_2(t)]\\
&+(\partial_0^c c_1)
 [c_1(t+2)+c_1(t-2)-2c_1(t)]\}.
\end{aligned}
\tag{20}
\]

The two coefficients outside the square brackets in (20) are evaluated at
the original `t`. The three traces retain the same `N^3 Z_N` and both
original arcs. Formula (20) follows from the squared ordered multiplier,
not from a continuum derivative approximation.

## 5. The sharpened quantitative signed criterion

Suppose the squared norm on the left side of (14) is at most `epsilon^2 W`,
where the real tolerance `epsilon` is nonnegative. Combining (14) and (19)
gives the exact sufficient upper bound

\[
\boxed{
 \frac{P}{Z_N^2}\le\frac W3
 \left\{\epsilon^2
 -\frac{G_+^2-(\partial_0^c c_1)^2}{c_2^2-c_1^2}
 -\frac{9\det[G_+G+(\partial_0^c c_1)H]}{4W^2}\right\}.}
 \tag{21}
\]

In particular strict negativity of the braces proves the required
negative numerator, with its displayed quantitative margin. Keeping the
exact value (20) instead of its lower bound gives the strongest version
of (14) from those measured rows. An entirely explicit weaker form of
(21), using the proved source floor (16), is

\[
 \frac{P}{Z_N^2}\le\frac W3
 \left\{\epsilon^2
 -\frac{G_+^2-(\partial_0^c c_1)^2}{c_2^2-c_1^2}
 -\frac{9G_+}{8W}e^{-2640N^4}\beta^{-80N^4}\right\}.
 \tag{22}
\]

The complete transverse source norm, and the original physical slope
premise (5), still have to be established at `beta=4 log N` for every
admitted cutoff. The explicit floor does not constitute that upper bound.
Equations (21)–(22) are a stronger target, not a claimed score increment.

## 6. Every transverse source in the existing four-reader Gram

For the source order `chi^E, chi^B, gamma_0 chi^E, gamma_0 chi^B`, the
complete weighted four-by-four Gram is exactly

\[
\begin{pmatrix}
 G_+G+(\partial_0^c c_1)H&G_+H+(\partial_0^c c_1)G\\
 G_+H+(\partial_0^c c_1)G&G_+G+(\partial_0^c c_1)H
\end{pmatrix}.
\tag{23}
\]

For any two columns, their transverse Gram entry is the corresponding
entry of (23) minus the product of its pairing with `gamma_0 chi` and
the conjugate pairing, divided by `W`. Equivalently, subtract the outer
product of the sum of the third and fourth columns of (23) with its
Hermitian transpose, divided by `W`. This is the complete complex Schur
complement, a positive semidefinite form. All original electric/magnetic
and independent-reader interference terms remain.

The full coefficient vector of the null source is exactly `(0,0,1,1)`.
Thus the new transverse forms still belong to the four-reader family:
their coefficients depend only on the cutoff, parameters and the original
integrated readings. Applying the already proved kinetic, plaquette,
centered-score and link-error forms to these coefficient vectors retains
their original constants and thermal cuts. Taking the full positive square
root of the Ward weight also remains within this family, since that square
root is a scalar linear combination of `I` and `gamma_0`.

For example, [gram], (22), bounds the magnitude of the complete electric
scalar coefficient by `1/beta`. Its transverse squared norm divided by
the original weighted current norm `W` is consequently at most

\[
\boxed{\frac1{\beta^2}\left\{
 \frac{[G_+G+(\partial_0^c c_1)H]_{11}}{W}
 -\frac{\left|[G_+H+(\partial_0^c c_1)G]_{11}
              +[G_+H+(\partial_0^c c_1)G]_{21}\right|^2}{W^2}
 \right\}.}
\tag{24}
\]

For `gamma_0 chi^E` the corresponding exact squared transverse ratio is
`det[G_+G+(partial_0^c c_1)H]/W^2`. Neither ratio is replaced by one.
The companion [same-cut calculation](same_cut_transverse_curvature.md)
proves that the original electric scalar coefficient is positive and
strictly less than `1/(2 beta)` for `beta>=2`. In that domain the factor
`1/beta^2` in (24) improves to `1/(4 beta^2)`. Every prescribed
`beta=4 log N` lies in this domain.
Equation (24) is an actual complete-source relative bound at its existing
cut. A new density, cubic or curvature mark lying outside this source
family cannot be inserted into (23) without proving its ordered source
identification. Equations (8)–(14) still apply to its complete sum, but
their remaining transverse norm has to be bounded.

## 7. Complete finite examples distinguish the improvement

Use the entire four-state positive transfer of [residual], (1)–(5), and
the full coherent spinor quartet there. Choose the complete current with
forward amplitudes `2u_-` on `|00><01|` and `u_+` on `|11><10|`, together
with both coherent reverse matrix elements. All four states, outputs,
ordinary partition and arc weights remain. For every admitted period its
Ward weight is positive definite: the folded hyperbolic factor exceeds
`3/5`, since `2^(N/3)>4`. This example is a declared finite transfer model,
not an evaluation of the original Wilson gauge integral.

For any real scalar coefficient `k`, set complete electric and magnetic
marks by

\[
 \chi^E=\frac12\chi-\frac23\gamma_0\partial_0^c\chi+k\chi,
 \qquad \chi^B=\chi-\chi^E.
 \tag{25}
\]

The full original heavy combination is exactly

\[
 \partial_0^c\chi+\frac34\gamma_0(\chi^E-\chi^B)
 =\frac32k\gamma_0\chi.
 \tag{26}
\]

Its whole weighted square is `9k^2W/4`, whereas its transverse square
is zero. The native numerator remains

\[
 \frac P{Z_N^2}=-\frac23
 \left\|[G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}
                  \partial_0^c\chi\right\|_t^2<0.
 \tag{27}
\]

Thus the earlier whole-residual norm test can fail by any prescribed
factor while the new transverse comparison succeeds exactly. Further
complete coherent source pairs orthogonal to the original current and
derivative show that the positive determinant term in (14) can recover
negative cases where even the simple transverse-norm-versus-derivative
test fails. The verifier retains such pairs; it also uses nonreal phases
to test the indispensable imaginary part in (9) and (12), positive and
zero numerator cases, and the semidefinite boundary in (5).

These examples certify the improvement of the inequality. They do not
establish its interacting physical premise. The original negative-endpoint
sign, critical mass selection and compatible trajectory remain open.

## 8. A one-sided coefficient criterion in the actual electric transverse norm

There is a useful exact alternative to bounding the whole expression in
(10) against the derivative norm. Suppose that for a real scalar `k` and
a complete remainder source `Phi`,

\[
 \partial_0^c\chi+\frac34\gamma_0(\chi^E-\chi^B)
 -k\gamma_0(\chi^E-\chi^B)-\Phi
 \ \in\ \mathbb C\gamma_0\chi.
 \tag{28}
\]

Here membership means a single integrated scalar multiple of the displayed
complete null source. This is a conditional exact decomposition, not a
claim that an arbitrary fitted coefficient is the physical mass shift.
All original fields and contacts must be present in any proof of (28).
The coefficient `k` may depend on the cutoff and parameters but not on
the individual integration variables.

Apply (8) to every term of (28). The transverse part of
`gamma_0(chi^E-chi^B)` is exactly twice the transverse part of
`gamma_0 chi^E`. Thus

\[
\begin{aligned}
 \partial_0^c\chi
 ={}&(2k-\tfrac32)\gamma_0
 \left[\chi^E-
 \frac{\langle\chi,[G_+I+(\partial_0^c c_1)\gamma_0]\chi^E\rangle_t}{W}
 \chi\right]\\
 &+\Phi-
 \frac{\langle\gamma_0\chi,
         [G_+I+(\partial_0^c c_1)\gamma_0]\Phi\rangle_t}{W}
 \gamma_0\chi.
\end{aligned}
\tag{29}
\]

Pair (29) with the complete transverse electric source in its first line,
using (13). Its squared norm is exactly the determinant in (12) divided
by `W`. Cauchy–Schwarz gives

\[
\boxed{\begin{aligned}
 \frac P{Z_N^2}\le{}&
 -(\tfrac32-2k)\frac{\det[G_+G+(\partial_0^c c_1)H]}{W}\\
 &+\left\|[G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}
 \left[\Phi-
 \frac{\langle\gamma_0\chi,
         [G_+I+(\partial_0^c c_1)\gamma_0]\Phi\rangle_t}{W}
 \gamma_0\chi\right]\right\|_t
 \sqrt{\frac{\det[G_+G+(\partial_0^c c_1)H]}{W}}.
\end{aligned}}
\tag{30}
\]

In particular, for `k<3/4`, if the squared remainder norm in (30) is at
most `epsilon^2 det[G_+G+(partial_0^c c_1)H]/W`, with real
`0<=epsilon<3/2-2k`, then

\[
 \boxed{
 \frac P{Z_N^2}\le
 -(\tfrac32-2k-\epsilon)
 \frac{\det[G_+G+(\partial_0^c c_1)H]}{W}<0.}
 \tag{31}
\]

No derivative lower bound is needed for (30)–(31). The complete null
multiple in (28) may be arbitrarily large. The coefficient on
`gamma_0(chi^E-chi^B)` is different: it is retained with its exact signed
coefficient `2k-3/2` and requires the one-sided threshold shown above.

The electric transverse source in (29) has four-reader coefficients

\[
 \left(0,0,
 1-\frac{\langle\chi,[G_+I+(\partial_0^c c_1)\gamma_0]\chi^E\rangle_t}{W},
 -\frac{\langle\chi,[G_+I+(\partial_0^c c_1)\gamma_0]\chi^E\rangle_t}{W}
 \right).
\]

Its full Ward-weighted source is therefore in the complete family of [gram].
Every inherited positive error form at its correct cut applies with
the **same** proved constant relative to its actual squared norm
`det[G_+G+(partial_0^c c_1)H]/W`. No exponentially small coefficient-space
floor or unproved electric-to-total-current ratio is needed for this
application.

To use that fact in (30), the complete transverse remainder has to be
identified with the controlled same-cut error acting on this complete
electric transverse source. That operator identity is an additional
physical premise. In particular a field-dependent error operator need
not commute with (8): subtracting the null component after applying it
is not the same as applying it after the subtraction. Source ordering,
thermal placement and every contact must be checked before importing
the inherited error constant. This note does not prove that identification
for the outstanding differentiated-density, cubic or transported-curvature
terms.

The subtraction is an estimate for the original numerator, not a change
to the physical current definitions or the mass/denominator prescription.
In particular the algebraic replacement `chi^E -> chi^E+k chi`,
`chi^B -> chi^B-k chi`, with real `k`, leaves the numerator unchanged,
but the original Ward determinant obeys

\[
 \frac{\widehat\delta}{Z_N^2}
 \ \longmapsto\ \frac{\widehat\delta}{Z_N^2}+kW.
 \tag{32}
\]

Indeed the two original electric derivative readers change by `-kG_+`
and `k partial_0^c c_1`. Their antisymmetric numerator change is zero,
whereas `c_1 tau_2-c_2 tau_1` changes by `kW`. Thus the estimate never
replaces the physical electric current by an optimized one when assessing
the original determinant, critical mass or any other Ward condition.

## 9. Sources and verification scope

The adjacent source manifest binds all imported files to immutable commit,
Git-blob and SHA-256 values. The primary November declaration is
[Calibration.lean][calibration], `SourceRead.TaperHol.test`, lines 99–105,
and `Calibration.Transported`, lines 167–171. It requires the original
marked/unmarked same-run density. The present subtraction keeps the original
Majorana density and marked normalization required by that source discipline;
it imports no QCD flavor or massless Majorana sign theorem.

The author replay `verify_transverse_heavy_residual.py` evaluates all
original finite matrices, every output, both arcs, the centered stencils,
the complex null quotient, full two- and four-reader Gram matrices,
the electric determinant identity, the sharper derivative bound and
the original independent history products. Its receipt records the
executed assertion count and source hashes. The distinct independent
native verifier and review are attributed separately. Finite replays
support the algebra above; they are not interacting gauge quadrature
or a proof of its missing all-cutoff physical bound. No new Lean
verification or scoring change is claimed.

[gram]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/reader_closed_current_gram.md
[residual]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/residual_gram_ward_orientation.md
[null]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c851d09810471aafb3c927d4d61b08db0e80c834/n1/research/openai_november_reproduction_20261201/rg/WARD_READER_NULL_DIRECTION.md
[heavy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2c176c5f0366f673052eabea30a6cc0397d39f59/n1/research/november_b08_ward_sign_20261202/native_heavy_spin_residual.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
