# Transverse spatial curvature at the original current cut and the exact electric scalar coefficient

Task `cliff40-16`, Issue 150, PR292, original Wilson–Majorana B08.3.3.
Human operator: 李博滔 / Li Botao. Derivation: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/transverse_physical_bound`; the scalar-variance supplier was proposed
by `/root`. The complete fundamental-holonomy equality and sharper scalar
coefficient were derived by the author. Input PR292 is
`e29f4c008f45ef84958ac43ecf7689e26127646a`; the inherited null-reader reduction
is pinned separately at PR268 `c851d09810471aafb3c927d4d61b08db0e80c834`.
The coordinator supplies the live instruction, ownership and publication
checks. Distinct internal AI review is separate.

**Result.** At the original potential-centered thermal cut, a spatial
plaquette multiplier times the full current can be centered in the exact
null direction with no loss of its original normalization. The complete
fundamental plaquette transporter has an exact transverse square determined
by the current-weighted mean plaquette deficit. This does not move an
internal changed source through a thermal arc. Separately, the exact
original electric scalar remainder has a positive coefficient strictly
less than `1/(2 beta)` for every `beta>=2`, improving the previous absolute
`1/beta` estimate.

## 1. Original weight and actual source placement

Use the complete marked source Hilbert space and original Ward readings
of [the full-reader theorem][gram] and [the null-reader donor][null].
The inherited current is `chi=chi^E+chi^B`. The inherited positive reader
weight, when the stated slope condition holds, is

\[
G_+I+(\partial_0^c c_1)\gamma_0,
\qquad G_+=-\partial_0^c c_2>|\partial_0^c c_1|.
\tag{1}
\]

Its complete current square is the original
`W=c_1 partial_0^c c_1-c_2 partial_0^c c_2`. Gamma multiplication is unitary
and commutes with (1), so the null column `gamma_0 chi` has the same square
`W>0`. The slope condition in (1) is not proved at the negative endpoint
by this note.

Every multiplication in Sections 2–3 acts on the complete propagated column

\[
T^{(t-2)/2}T_{(\gamma_0\chi)_a}T^{(N-t-2)/2},
\qquad t=N/3,
\tag{2}
\]

after both original transfer arcs and the original marked source have been
formed. The norm uses every original open spinor row `a`, the weight (1),
and the original normalization `N^3 Z_N`. A scalar multiplier at the left
of (2) is not a change of the middle mark `T_(gamma_0 chi)`.

For a bounded scalar spatial-gauge multiplication `f`, use the normalized
expectation in this full positive column state, denoted by
`<f>_(gamma_0 chi,Ward)`. Explicitly it is

\[
\begin{aligned}
\langle f\rangle_{\gamma_0\chi,\mathrm{Ward}}
={1\over N^3Z_N W}\sum_{a,b}
 [G_+I+(\partial_0^c c_1)\gamma_0]_{ab}\,
\operatorname{Tr}_{\rm phys}\Big[
 &(T^{(t-2)/2}T_{(\gamma_0\chi)_a}T^{(N-t-2)/2})^\dagger\\
 &f\,(T^{(t-2)/2}T_{(\gamma_0\chi)_b}T^{(N-t-2)/2})
\Big].
\end{aligned}
\tag{3}
\]

Thus `<1>_(gamma_0 chi,Ward)=1`. No absolute Pfaffian, shortened trace or
different source denominator is used.

For any original spatial plaquette `p` at this potential-centered cut,
the bound in [gram], equation (20), applies to (3). Indeed the full positive
square root of (1) times `gamma_0 chi` is a scalar combination of all four
original source columns. Its coefficients depend only on the integrated
readings and external parameters, and not on the gauge fields being
integrated. Consequently, at `m=-1/2`, `beta=4 log N`,

\[
\begin{aligned}
0\le
\left\langle1-\tfrac12\operatorname{tr}_{\mathbf2}U_p
\right\rangle_{\gamma_0\chi,\mathrm{Ward}}
&\le\epsilon,\\
\epsilon&=
\frac{\frac{16935}{2}+6\log(13/2)+3\log1536
          +\frac{521}{2}\log(4\log N)}{12\log N}.
\end{aligned}
\tag{4}
\]

The expectation is also at most two. Equation (4) is an actual current
bound, conditional only on positivity of the chosen Ward weight; no new
relative-density comparison is assumed.

## 2. Exact scalar subtraction and bounded transverse variance

The real multiplier `1-tr_2(U_p)/2` lies between zero and two pointwise.
Its orthogonal subtraction off the exact null direction uses its actual
expectation (3). The resulting relative square is exactly

\[
\begin{aligned}
&\left\langle
 \left[1-\tfrac12\operatorname{tr}_{\mathbf2}U_p
 -\left\langle1-\tfrac12\operatorname{tr}_{\mathbf2}U_p
              \right\rangle_{\gamma_0\chi,\mathrm{Ward}}\right]^2
 \right\rangle_{\gamma_0\chi,\mathrm{Ward}}\\
&=\left\langle
       (1-\tfrac12\operatorname{tr}_{\mathbf2}U_p)^2
   \right\rangle_{\gamma_0\chi,\mathrm{Ward}}
 -\left\langle1-\tfrac12\operatorname{tr}_{\mathbf2}U_p
   \right\rangle_{\gamma_0\chi,\mathrm{Ward}}^2\\
&\le
 \left\langle1-\tfrac12\operatorname{tr}_{\mathbf2}U_p
   \right\rangle_{\gamma_0\chi,\mathrm{Ward}}
 \left[2-\left\langle1-\tfrac12\operatorname{tr}_{\mathbf2}U_p
   \right\rangle_{\gamma_0\chi,\mathrm{Ward}}\right].
\end{aligned}
\tag{5}
\]

The inequality follows by multiplying the exact nonnegative scalar
`(1-tr_2(U_p)/2)(1+tr_2(U_p)/2)` into the positive state (3). Equivalently,
the square of a multiplier in `[0,2]` is at most twice that multiplier.
For any complex scalar subtraction coefficient, completing its absolute
square adds the nonnegative squared distance from the mean in (3).
Therefore (5) is the optimal subtraction by a constant multiple of the
null column. A field-dependent multiple is not erased; its entire variance
remains.

The scalar function `x(2-x)` increases on `[0,1]` and is at most one on
`[0,2]`. Applying (4) therefore gives the valid bound for every admitted
period,

\[
\boxed{
\text{transverse squared norm relative to }W
\le
\begin{cases}
\epsilon(2-\epsilon),&0\le\epsilon\le1,\\
1,&\epsilon\ge1.
\end{cases}}
\tag{6}
\]

In particular an upper bound larger than one cannot be substituted into
the decreasing part of `x(2-x)`. The second line in (6) is essential for
the finite prefix with the present conservative constants. Equality in
the scalar upper estimate is possible for a complete positive state
supported on plaquette values `U_p=I` and `U_p=-I`; the constant is sharp
without additional physical input. This sharpness example is not an
identification of the original interacting distribution.

## 3. Complete fundamental plaquette transport

There is a stronger exact transporter interpretation of the right side of
(5). Tensor the full columns (2) with the entire two-dimensional
fundamental auxiliary identity, retaining both auxiliary rows and columns.
Their squared norm is exactly `2W`. Left multiplication by the original
unitary `U_p` preserves this norm. Its normalized overlap with the null
column is exactly

\[
\left\langle\tfrac12\operatorname{tr}_{\mathbf2}U_p
\right\rangle_{\gamma_0\chi,\mathrm{Ward}}
=1-\left\langle1-\tfrac12\operatorname{tr}_{\mathbf2}U_p
\right\rangle_{\gamma_0\chi,\mathrm{Ward}}.
\tag{7}
\]

For SU(2) this overlap is real. Subtracting this one constant times the
complete auxiliary null column gives the exact relative square

\[
\boxed{
1-\left\langle\tfrac12\operatorname{tr}_{\mathbf2}U_p
\right\rangle_{\gamma_0\chi,\mathrm{Ward}}^2
=
\left\langle1-\tfrac12\operatorname{tr}_{\mathbf2}U_p
\right\rangle_{\gamma_0\chi,\mathrm{Ward}}
\left[2-\left\langle1-\tfrac12\operatorname{tr}_{\mathbf2}U_p
\right\rangle_{\gamma_0\chi,\mathrm{Ward}}\right].}
\tag{8}
\]

The normalization in (8) is `2W`, with the auxiliary factor two on both
sides. The same result holds for the transport error `U_p-I`, because
subtracting the identity changes only the constant null component. Thus
(6) bounds this complete same-cut transporter, while its uncentered
chord square is exactly twice the mean deficit in (4).

The auxiliary output is gauge covariant. Its complete auxiliary trace is
gauge invariant. These are Hilbert–Schmidt maps from the original physical
domain into the full kinematic space with the complete auxiliary factor;
no Gauss projection is inserted after multiplication by `U_p`. The unitary
identity `U_p^dagger U_p=I` is used before tracing the auxiliary factor.

Equations (5)–(8) price a genuine field-dependent transverse curvature or
holonomy multiplier at the already established outer cut. They do not
identify that column with a temporal transporter, a changed internal
clover, or a whole product of kinetic half-conjugations.

The original complete spatial clover itself has an exact transverse
statement at this cut. Retain all four based leaves from [the original
current definition][current], equation (4), and both orientations of each
leaf:

\[
F_{ij}(x)=\frac18\sum_{p\in\mathrm{clover}_{ij}(x)}(U_p-U_p^\dagger),
\qquad \operatorname{tr}_{\mathbf2}F_{ij}(x)=0.
\tag{8a}
\]

Consequently multiplication of the complete auxiliary column by this
matrix is already orthogonal to its null direction. Its full auxiliary
overlap is zero before the gauge integration, because the auxiliary trace
in (8a) vanishes. Cauchy–Schwarz over the four leaves, with their exact
coefficient `1/8`, gives

\[
\begin{aligned}
\left\langle\tfrac12\operatorname{tr}_{\mathbf2}
                   (F_{ij}^\dagger F_{ij})
\right\rangle_{\gamma_0\chi,\mathrm{Ward}}
&\le\frac14\sum_{p\in\mathrm{clover}_{ij}(x)}
 \left\langle1-\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)^2
 \right\rangle_{\gamma_0\chi,\mathrm{Ward}}\\
&\le
\begin{cases}
\epsilon(2-\epsilon),&0\le\epsilon\le1,\\
1,&\epsilon\ge1.
\end{cases}
\end{aligned}
\tag{8b}
\]

Indeed `(U_p-U_p^dagger)^dagger(U_p-U_p^dagger)` is exactly
`4[1-(tr_2 U_p/2)^2]I_2`. The first Cauchy factor is `4/64`, producing
`1/4` after this identity. For the second line, the actual leaf expectation
is twice its mean deficit minus its mean squared deficit. Nonnegative
variance bounds this above by the mean deficit times two minus that mean.
Apply the increasing branch or universal cap exactly as in (6). No leaf
or cross term is set to zero.

For a full spatially transported clover
`U_(x,l) F_ij(x+l) U_(x,l)^dagger`, pointwise unitary conjugation preserves
its auxiliary square and trace. Thus the full spatial difference

\[
U_{x,l}F_{ij}(x+\hat l)U_{x,l}^\dagger-F_{ij}(x)
\tag{8c}
\]

is also exactly transverse and has squared norm relative to `2W` at most
four times (8b). The corresponding centered spatial difference has at
most the bound in (8b). Multiplication by a spatial Clifford matrix
`gamma^{ij}` preserves the weight (1) and its norm; the sum over all three
spatial planes is bounded by nine times (8b), with every original output
spinor row kept. The three-plane sum for the forward difference (8c)
therefore costs thirty-six times (8b); the factor nine applies to the
clover itself or its centered spatial difference. These statements act on
the complete original current
already propagated in (2). They do not replace the shifted gluino inside
the native product-rule mark by that current, and they do not use (4) for
temporal plaquettes.

The clover conclusion also holds on any nonzero complete source in the
original four-reader plane. Replace `gamma_0 chi` in (2)–(4) by that
whole source and normalize by its own positive Ward square; the same
epsilon applies. The full auxiliary trace of a clover is zero even in a
mixed pairing between two different source columns. Thus its product
with any such source is orthogonal to the auxiliary null column built
from the original `gamma_0 chi`.

In particular use the complete transverse electric source

\[
\left[\gamma_0\chi^E
-\gamma_0\chi\,
 \frac{\langle\chi,[G_+I+(\partial_0^c c_1)\gamma_0]\chi^E\rangle_t}
      {W}\right]_a.
\tag{8d}
\]

The original Gram `G` and its gamma0 reading `H` are precisely those of
[gram], equation (15). The companion [full transverse calculation](transverse_heavy_residual.md)
gives the exact Ward square of (8d) as

\[
\frac{\det\bigl[G_+G+(\partial_0^c c_1)H\bigr]}{W}>0.
\tag{8e}
\]

Apply (8b) to the fully propagated source (8d). Its complete clover product
is already null-orthogonal, and its square divided by twice (8e) is bounded
by the same piecewise expression in (6). The factor two is again the full
auxiliary factor. This estimates such a same-cut clover term directly on
the electric Schur-complement scale. No ratio of `W` to (8e) is introduced.
The factors four, nine and thirty-six for the specified spatial differences
and Clifford sums persist unchanged. Identifying an actual internal heavy
residual with these particular same-cut columns remains a separate task.

The auxiliary trace in these statements is essential. The original heavy
source instead contracts the adjoint curvature with its gluino before the
complete coherent source map is formed. A traceless auxiliary multiplier
is not asserted to stay null-orthogonal after that different contraction.
To apply (8b) or (8e) to an original changed term, one must prove an equality
between its fully propagated four-step marked operator and the stated
same-cut product followed by the actual complete colour and fermion
contraction, with that contraction bounded in the original Ward norm.
Equivalently, a direct inequality for that complete marked operator can
replace the factorization. Neither an internal-to-outer-cut equality nor
the required contraction bound is supplied by auxiliary trace zero alone.

## 4. Strict sign and factor-two improvement of the exact scalar remainder

The original Wilson convolution normalization and derivative in
[the complete centered-score theorem][score], Section 1 and equations (14) and (19), are

\[
\lambda_0=2e^{-\beta}\frac{I_1(\beta)}{\beta},\qquad
\partial_\beta\log\lambda_0=\frac{I_2(\beta)}{I_1(\beta)}-1.
\tag{9}
\]

The complete scalar electric term in its equation (20) is therefore

\[
\left[1-\frac{I_2(\beta)}{I_1(\beta)}-\frac1\beta\right]T_{\chi^E}.
\tag{10}
\]

For every `beta>=2` its exact coefficient obeys the stronger statement

\[
\boxed{
0<1-\frac{I_2(\beta)}{I_1(\beta)}-\frac1\beta
<\frac1{2\beta}.}
\tag{11}
\]

Here `I_1,I_2` are the same full modified Bessel functions as in the donor.
For the proof, their ratio is the expectation of `x` under the complete
positive measure proportional to
`exp(beta x)(1-x^2)^(1/2) dx` on `[-1,1]`. Its derivative is the strictly
positive variance. The exact Bessel recurrence gives

\[
\left(\frac{I_2}{I_1}\right)'
=1-\left(\frac{I_2}{I_1}\right)^2
  -\frac3\beta\frac{I_2}{I_1}>0.
\tag{12}
\]

Since the ratio is positive, solving this strict quadratic inequality gives

\[
\frac{I_2}{I_1}
<\sqrt{1+\frac9{4\beta^2}}-\frac3{2\beta}
\le1-\frac1\beta,
\qquad\beta\ge2.
\tag{13}
\]

The second comparison is equivalent to `beta>=2`; it is equality at two,
but the first comparison remains strict there. This proves positivity in
(11).

For the opposite bound, at `beta=3/2` the ratio is strictly greater than
`1-3/(2 beta)=0`. At any equality with that elementary function, (12) gives

\[
\left(\frac{I_2}{I_1}\right)'
-\left(1-\frac3{2\beta}\right)'
=\frac3{4\beta^2}>0.
\tag{14}
\]

A first crossing from above would have nonpositive derivative difference,
which contradicts (14). Hence `I_2/I_1>1-3/(2 beta)` for every `beta>=3/2`.
Substitution into (10) proves the strict upper estimate in (11).

Every prescribed `beta=4 log N`, `N>=36`, lies above two. Consequently
the original coefficient in (10) is positive and strictly below
`1/(8 log N)`. Whenever the electric scalar source is measured after the
exact null subtraction in the companion calculation, the coefficient
square is strictly below `1/(4 beta^2)`, replacing the earlier
`1/beta^2` factor. The complete four-reader Schur complement and the
original interference denominator still remain; (11) does not replace
either by one. The exact source in (10) is `chi^E`, not `gamma_0 chi^E`.
An additional gamma multiplication in a full heavy residual must be
proved from its actual source order before changing this placement.

## 5. What survives the subtraction in the full heavy source

The source [native heavy-spin identity][native], equations (3)–(8), keeps
the complete spatial Wilson–Dirac action on the gluino and every
transported-curvature difference. Its electric curvature coefficient
anticommutes with `gamma_0`, while its magnetic coefficient commutes.
Thus even a common change of the temporal fermion coefficient couples to
`gamma_0(chi^E-chi^B)` in the heavy equation. It is not automatically a
scalar multiple of the null source `gamma_0 chi`. Its surviving square
is the nonzero electric/magnetic Schur complement calculated in the
companion note. Only an exactly identified scalar multiple of the null
source can be removed without an estimate of the remainder.

The canonical-factor calculation [connection], equations (6), (9) and
(10), retains the quadratic connection, its product with the complete
fermion row and both source orders. Its absolute two-incident connection
bound is eight at this endpoint. Changing the frame also changes both
adjacent kinetic endpoints. Neither this absolute bound nor the null
subtraction moves the resulting differentiated or cubic mark to (2).
The exact centered-score/density identity [score], equations (20)–(21),
likewise retains the commutator with the differentiated full density and
the remaining Haar derivative. Those operators have not been identified
as the same-cut scalar or unitary multipliers estimated above.

There is an exact check that subtraction alone cannot supply a universal
Gaussian-source comparison. In [the complete Gaussian-slice donor][gaussian],
equations (6), (8), (10) and (12), the actual full transfer preserves each
fermion occupation pattern. Each of the six complete elementary CAR rows
changes exactly one of the three occupations. The full differentiated
source and its adjoint change all three occupations, with both of the
donor's terms retained. Therefore every mixed two-arc trace of that
differentiated source with every elementary row is exactly zero, for all
arc lengths. The differentiated source is already transverse to the
entire elementary source plane. Any constant spinor-row weight preserves
these mixed zeros.

Subtracting a null reader in that plane consequently leaves the existing
complete relative lower bound unchanged, with the donor's own unshortened
two-arc powers and its original unweighted sum of all six elementary rows
and both differentiated rows. The following numerical constant is not
asserted for an arbitrary different output weight:

\[
\frac{4225}{1834827}\left(\frac{24}{7}\right)^{N/3}.
\tag{15}
\]

All sixteen states, both differentiated-source terms, all six elementary
rows, both arcs and the same positive partition remain. This is a
consistent auxiliary Gaussian-slice model, not the Wilson theory. The
original Wilson electric current already contains higher odd source
terms; the complete physical cancellation or relative comparison is
not excluded by (15). This calculation only identifies why the local
Gaussian-density and CAR bounds alone do not establish that comparison.

## 6. Verification and source scope

The adjacent exact checker verifies the full four-spinor weighted variance,
optimal scalar subtraction, complete two-row auxiliary holonomy, the
piecewise bound in (6), all eight oriented terms of each complete clover,
the spatial difference factors, all three Clifford planes and the exact
electric Schur-complement normalization. It checks strict rational
Bessel-ratio enclosures and the Riccati/barrier algebra. It also verifies
the full sixteen-state occupation
support and direct two-arc mixed zeros of the existing consistent Gaussian
fixture. Its finite checks support the displayed proofs; they do not
evaluate the original interacting gauge integral or infer all periods
from samples.

Run from this directory, with the immutable input cache in `source_cache`:

```sh
python3 -I -B verify_same_cut_transverse_curvature.py --source-cache source_cache --output same_cut_transverse_curvature_receipt.json
```

The final author replay passes **335 exact assertions**, including the
byte count, SHA-256 and Git blob checks of all eight pinned source files.
The receipt binds the proof, checker and source-manifest bytes and records
the precise auxiliary scope of each finite fixture. The Bessel enclosures
use only positive rational series and rigorously bounded rational tails.

The primary November [Calibration.lean][calibration], lines 99–105 and
167–171, requires the actual marked/unmarked same-run density. Equations
(2)–(8) use that normalization discipline on the original Majorana current.
No QCD flavor theorem, original negative Ward sign, score increment or
new Lean verification is claimed. The complete original transverse
heavy residual at its internal source placement remains to be bounded.

[gram]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/reader_closed_current_gram.md
[null]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c851d09810471aafb3c927d4d61b08db0e80c834/n1/research/openai_november_reproduction_20261201/rg/WARD_READER_NULL_DIRECTION.md
[native]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2c176c5f0366f673052eabea30a6cc0397d39f59/n1/research/november_b08_ward_sign_20261202/native_heavy_spin_residual.md
[gaussian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2c176c5f0366f673052eabea30a6cc0397d39f59/n1/research/november_b08_ward_sign_20261202/gaussian_slice_source_comparison_obstruction.md
[connection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/current_normalized_heavy_halo/connection/canonical_electric_metric_connection.md
[score]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md
[current]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
