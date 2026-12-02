# Quantitative transport leakage of the complete original current

Task `cliff40-16`, Issue 150, original Wilson–Majorana B08.3.3, PR292.
Human operator: 李博滔 / Li Botao. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/null_reader_algebra`, 2026-12-02. The instruction revision is main
`496b64b7c802cf87e13431a8b22630ea45a352a2`; the scientific input is PR292
`4c0b7dd456020c8b721e2b034e493e4e83934808`. The complete density identity is
pinned independently at `adc7d29c6d646b400995891e069f0dcb967f2a25`.
This file extends the exact source-placement question in the previous
[cross-review][placement]. It does not change any frozen input file.

**Result.** The actual electric spectral multiplier has an explicit
null-leakage bound in terms of the original current and its three
neighboring-clock readings. Its deviation from its zero-frequency gamma
factor has the sharp universal constant `8(3-2 sqrt(2))/3`. After the
original heavy centered-average coefficient is included, the leakage
square is an exact expression in those readings. The transported null
pieces of the full spatial source cancel with their original explicit
spatial partners before norms are taken. No auxiliary color factor or
selected fermionic sector is used in any of these statements.

The physical reader-slope premise and an upper bound for the remaining
complete transverse heavy source are still required for the original
negative endpoint. The bounds here do not assert that endpoint or award
score credit.

## 1. Original contractions, weight and derivative domain

Use `m=-1/2`, `3|N`, `N>=36`, `t=N/3`, and `beta>=1`. All source symbols,
the original partition `Z_N`, and the complete marked two-arc inner
product retain [the full transverse theorem][transverse], (2)--(4).
The norm used below is precisely

\[
\|\Phi\|_{\mathrm{Ward}}^2
=\langle\Phi,[G_+I+(\partial_0^c c_1)\gamma_0]\Phi\rangle_t,
\qquad
G_+\ge|\partial_0^c c_1|,
\qquad G_+>0.
\tag{1}
\]

The weight may be semidefinite; the complete original current satisfies
`c_2>|c_1|`, so its null-reader square remains

\[
W=G_+c_2+(\partial_0^c c_1)c_1>0.
\tag{2}
\]

For every complete source, the already established subtraction is

\[
\Phi_\perp
=\Phi-\gamma_0\chi\,
\frac{\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]\Phi\rangle_t}{W}.
\tag{3}
\]

This is one integrated scalar coefficient in the complete marked space,
not a coefficient chosen on separate gauge fields or histories. The
subscript in (3) retains its meaning from [transverse]. At the
semidefinite boundary all orthogonality statements are in its seminorm
quotient. The exact original identities are

\[
\begin{aligned}
\langle\partial_0^c\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]\gamma_0\chi\rangle_t&=0,\\
\langle\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]\partial_0^c\chi\rangle_t
 &=-[G_+^2-(\partial_0^c c_1)^2],\\
\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]\chi\rangle_t
 &=G_+c_1+(\partial_0^c c_1)c_2.
\end{aligned}
\tag{4}
\]

These are complex equalities with real displayed values. The exact
derivative square is already a neighboring-clock reading:

\[
\begin{aligned}
\|\partial_0^c\chi\|_{\mathrm{Ward}}^2
={1\over4}\big\{&G_+[c_2(t+2)+c_2(t-2)-2c_2(t)]\\
&+(\partial_0^c c_1)
 [c_1(t+2)+c_1(t-2)-2c_1(t)]\big\}.
\end{aligned}
\tag{5}
\]

Both coefficients outside the square brackets are evaluated at the
original `t`. Every trace retains both original arcs and `N^3 Z_N`.
The shortest remaining squared-trace arc exponent is at least eight;
the corresponding unsquared Hilbert--Schmidt factor can have exponent
four at `N=36`.

The [density supplier][density], (13)--(17) and (22), has already formed
the entire color/direction contraction in each original electric output.
Its temporal-spin blocks retain both coherent orders. Only after that
contraction is its spectral multiplier applied to the whole invariant
mark. The following calculation operates at precisely that stage. It
does not infer an original color--fermion contraction from an auxiliary
matrix trace, or commute a native spatial gamma matrix through a
differently ordered row.

## 2. The exact multiplier in all four original outputs

For every ordered pair of positive transfer eigenvalues `lambda_r` and
`lambda_s`, the complete electric multiplier in [density], (22), at
`m=-1/2` is exactly

\[
\boxed{
\frac{-2(\lambda_r^2-\lambda_s^2)I
      -3\lambda_r\lambda_s\gamma_0}
     {2(\lambda_r^2+\lambda_s^2)+5\lambda_r\lambda_s}.}
\tag{6}
\]

Indeed its native positive temporal block is
`(lambda_s/2-lambda_r)/(lambda_r+lambda_s/2)`, and its negative block is
`(lambda_s-lambda_r/2)/(lambda_s+lambda_r/2)`. Combining these two
blocks gives (6) without discarding either. A full change to the original
reader frame conjugates the entire matrix (6) and its Ward weight by
the same unitary.

The absolute value of each native scalar block is at most one. The
original centered derivative acts on this same ordered pair by

\[
\frac{\lambda_r^2-\lambda_s^2}{2\lambda_r\lambda_s}.
\tag{7}
\]

Thus all bounds below use actual marked derivatives. No bounded inverse
of the transfer, or change of the two-arc weights, is assumed. Every
rational expression in (6) is bounded before the complete pair sum.
The unbounded polynomial expressions that occur later have the
neighboring-clock domain supplied by (5).

## 3. A direct quantitative bound using the exact null cancellation

In the next displays the words “electric multiplier” refer exactly to
(6), acting on the whole marked source. Dividing the numerator and
denominator of (6) by `lambda_r lambda_s` shows that the positive
denominator is at least nine. On the full null source `gamma_0 chi`,
the resulting numerator is exactly
`-4 gamma_0 partial_0^c chi-3 chi`. Consequently

\[
\begin{aligned}
\|\text{electric multiplier}\,(\gamma_0\chi)\|_{\mathrm{Ward}}^2
&\le {1\over81}
 \|4\gamma_0\partial_0^c\chi+3\chi\|_{\mathrm{Ward}}^2\\
&={16\over81}\|\partial_0^c\chi\|_{\mathrm{Ward}}^2+{W\over9}.
\end{aligned}
\tag{8}
\]

For the first inequality, enlarge the **whole squared numerator** by
the uniform denominator bound before summing. The cross term then
vanishes by (4). A varying denominator must not be retained on that
cross term and then removed using (4).

Subtraction (3) lowers the norm. The original multiplier is also a
contraction. These two independent estimates give the actual bound

\[
\boxed{
\|(\text{electric multiplier}\,(\gamma_0\chi))_\perp\|_{\mathrm{Ward}}^2
\le
\min\left\{
 W,\ {16\over81}\|\partial_0^c\chi\|_{\mathrm{Ward}}^2+{W\over9}
\right\}.}
\tag{9}
\]

Every quantity on the right is an original reading in (2) and (5).
Unlike line-invariance of the null source, inequality (9) is proved for
the actual pair-dependent multiplier.

## 4. The sharp derivative constant after retaining the gamma factor

At equal transfer eigenvalues (6) is `-gamma_0/3`. Thus its action on
`gamma_0 chi` contains the full current `-chi/3`. This contribution
cannot in general be erased as a multiple of `gamma_0 chi`.

For arbitrary positive eigenvalues, the modulus of the difference
between (6) and `-gamma_0/3`, divided by the absolute multiplier (7),
is at most

\[
\frac{4\left[1-
 \left({|\lambda_r-\lambda_s|\over\lambda_r+\lambda_s}\right)^2\right]}
 {3\left[3-{|\lambda_r-\lambda_s|\over\lambda_r+\lambda_s}\right]}.
\tag{10}
\]

For unequal eigenvalues this follows by factoring their difference
from (6); both temporal-spin blocks are included. At equality the
matrix difference and the derivative multiplier both vanish, so the
resulting non-divided inequality still holds exactly.

The exact upper endpoint of (10) follows from the nonnegative identity

\[
\begin{aligned}
&{8\over3}(3-2\sqrt2)
-\frac{4\left[1-
 \left({|\lambda_r-\lambda_s|\over\lambda_r+\lambda_s}\right)^2\right]}
 {3\left[3-{|\lambda_r-\lambda_s|\over\lambda_r+\lambda_s}\right]}\\
&\quad=
\frac{4\left[
 {|\lambda_r-\lambda_s|\over\lambda_r+\lambda_s}-(3-2\sqrt2)
 \right]^2}
 {3\left[3-{|\lambda_r-\lambda_s|\over\lambda_r+\lambda_s}\right]}\ge0.
\end{aligned}
\tag{11}
\]

Equality is attained by one of the two temporal-spin factors when
`lambda_r/lambda_s=sqrt(2)`, or by the reversed pair with the other
factor. Thus `8(3-2 sqrt(2))/3` is the sharp constant for this uniform
spectral derivative comparison. It is strictly smaller than `1/2`.

For every complete source `Phi` in the centered-derivative form domain,
multiplication by the actual positive two-arc weights, followed by the
complete pair sum, proves

\[
\|[\text{electric multiplier}+\gamma_0/3]\Phi\|_{\mathrm{Ward}}
\le {8\over3}(3-2\sqrt2)
       \|\partial_0^c\Phi\|_{\mathrm{Ward}}.
\tag{12}
\]

Apply this to `gamma_0 chi`, and then subtract the original null
component. Its constant gamma contribution has the exactly known
square

\[
\|\chi_\perp\|_{\mathrm{Ward}}^2
=W-{[G_+c_1+(\partial_0^c c_1)c_2]^2\over W}.
\tag{13}
\]

The triangle inequality now gives a second original-reader bound:

\[
\boxed{\begin{aligned}
&\|(\text{electric multiplier}\,(\gamma_0\chi))_\perp\|_{\mathrm{Ward}}\\
&\quad\le {1\over3}
 \left\{W-{[G_+c_1+(\partial_0^c c_1)c_2]^2\over W}\right\}^{1/2}
 +{8\over3}(3-2\sqrt2)\|\partial_0^c\chi\|_{\mathrm{Ward}}.
\end{aligned}}
\tag{14}
\]

The smaller of (9) and the square of (14) can be retained. No
uncontrolled different-source norm appears. The current term in (13)
is the existing original-current Schur complement; it is not set to
zero or replaced by an electric normalization.

### Direct bound for the actual color-contracted electric channel

The actual electric source in the density identity is `chi^E` with its
original color--fermion contraction. Its full complex null coefficient
is already an entry of the original four-reader Gram:

\[
\frac{\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]\chi^E\rangle_t}{W}
=\frac{[G_+H+(\partial_0^c c_1)G]_{11}
       +[G_+H+(\partial_0^c c_1)G]_{21}}{W}.
\tag{14a}
\]

Combining its exact transport-leakage term with (9) proves the concrete
original-current relative estimate

\[
\boxed{\begin{aligned}
&{1\over W}\left\|
 {\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]\chi^E\rangle_t\over W}
 (\text{electric multiplier}\,(\gamma_0\chi))_\perp
 \right\|_{\mathrm{Ward}}^2\\
&\quad\le
 {\left|[G_+H+(\partial_0^c c_1)G]_{11}
       +[G_+H+(\partial_0^c c_1)G]_{21}\right|^2\over W^2}
 \min\left\{1,
 {16\|\partial_0^c\chi\|_{\mathrm{Ward}}^2\over81W}+{1\over9}
 \right\}.
\end{aligned}}
\tag{14b}
\]

All factors are actual original four-reader or neighboring-clock
readings. This bounds the electric transport leakage with its original
color--fermion contraction; there is no remaining auxiliary contraction
constant or different-source norm in (14b). The smaller bound (14) may
replace the second factor in (14b) after squaring and division by `W`.

For completeness, the entire transported electric source also obeys

\[
\boxed{\begin{aligned}
&\|(\text{electric multiplier}\,\chi^E)_\perp\|_{\mathrm{Ward}}\\
&\quad\le
 \left\{[G_+G+(\partial_0^c c_1)H]_{11}
 -{\left|[G_+H+(\partial_0^c c_1)G]_{11}
       +[G_+H+(\partial_0^c c_1)G]_{21}\right|^2\over W}
 \right\}^{1/2}\\
&\qquad+
 {\left|[G_+H+(\partial_0^c c_1)G]_{11}
       +[G_+H+(\partial_0^c c_1)G]_{21}\right|\over W}
 \min\left\{W,
 {16\over81}\|\partial_0^c\chi\|_{\mathrm{Ward}}^2+{W\over9}
 \right\}^{1/2}.
\end{aligned}}
\tag{14c}
\]

The first term is the exact transverse electric square before transport;
the multiplier is a contraction on that entire source. The second is
the leakage just bounded. All interference terms remain complex. A
factor `gamma_0` has not been added to `chi^E`, so (14c) uses its actual
four-reader entry and does not silently replace it by the electric
determinant.

## 5. Correlated electric and spatial leakage before the heavy step

Let `Phi` here be the **entire original spatial source** in [density],
(15), together with its creator partner (14), after the native
`gamma_0 gamma_i` contraction, the unchanged factor `1/beta`, and the
two adjacent transfers of that supplier's (2). This definition retains
all site/color indices, the full Wilson difference, the pairing term,
every coefficient derivative and both coherent orders. It supplies no
bound for that source.

At this endpoint the spatial multiplier is exactly (6) plus `gamma_0`:

\[
\frac{\lambda_s}{\lambda_r+\lambda_s/2}
=1+\frac{\lambda_s/2-\lambda_r}{\lambda_r+\lambda_s/2},
\qquad
-\frac{\lambda_r}{\lambda_s+\lambda_r/2}
={\lambda_s-\lambda_r/2\over\lambda_s+\lambda_r/2}-1.
\tag{15}
\]

Therefore the exact complete force in [density] is
`(electric multiplier) chi^E + (electric multiplier+gamma_0) Phi`.
Separate only the single integrated null components of these two
complete sources using (3). Their combined transported contribution
after the same subtraction is exactly

\[
\begin{aligned}
&{\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0](2\Phi-\chi^E)\rangle_t
  \over3W}\,\chi_\perp\\
&\quad+
 {\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0](\chi^E+\Phi)\rangle_t\over W}
 \bigl([\text{electric multiplier}+\gamma_0/3]\gamma_0\chi\bigr)_\perp.
\end{aligned}
\tag{16}
\]

In particular its norm is at most

\[
\begin{aligned}
&{\left|\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0](2\Phi-\chi^E)\rangle_t\right|
  \over3W}\,\|\chi_\perp\|_{\mathrm{Ward}}\\
&\quad+{8\over3}(3-2\sqrt2)
 {\left|\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0](\chi^E+\Phi)\rangle_t\right|\over W}
 \|\partial_0^c\chi\|_{\mathrm{Ward}}.
\end{aligned}
\tag{17}
\]

Both coefficients are the full complex original readings. Formula
(17) retains their actual electric/spatial correlations rather than
charging two independent leakage bounds. The electric term is the
original `chi^E`, not `gamma_0 chi^E`; its transverse square uses the
corresponding entry of the full four-reader Schur complement. If an
actual heavy-source formula contains an extra `gamma_0`, the entire
identity and every source must be multiplied by that matrix together.
No gamma placement is inferred from a desired determinant formula.

## 6. Exact original heavy coefficient and cancellation of spatial null pieces

The complete force enters the heavy electric identity in [density],
(19)--(20), with its actual centered-average coefficient. On each
ordered pair, direct multiplication of (6) gives

\[
\begin{aligned}
&-\left[{\lambda_r^2+\lambda_s^2\over2\lambda_r\lambda_s}
          +{5\over4}\right]
 { -2(\lambda_r^2-\lambda_s^2)I-3\lambda_r\lambda_s\gamma_0
  \over2(\lambda_r^2+\lambda_s^2)+5\lambda_r\lambda_s}\\
&\qquad={\lambda_r^2-\lambda_s^2\over2\lambda_r\lambda_s}I
          +{3\over4}\gamma_0.
\end{aligned}
\tag{18}
\]

Thus the heavy-weighted transported null source is exactly
`gamma_0 partial_0^c chi+3 chi/4`, with the sign shown in (18).
Its leakage is no longer an unevaluated spectral variance. The exact
square is

\[
\boxed{\begin{aligned}
&\left\|\left[\gamma_0\partial_0^c\chi+{3\over4}\chi\right]_\perp
       \right\|_{\mathrm{Ward}}^2\\
&\quad=\|\partial_0^c\chi\|_{\mathrm{Ward}}^2+{9\over16}W\\
&\qquad-
 {\left\{-[G_+^2-(\partial_0^c c_1)^2]
          +{3\over4}[G_+c_1+(\partial_0^c c_1)c_2]\right\}^2\over W}.
\end{aligned}}
\tag{19}
\]

The un-subtracted cross term vanishes by the first identity in (4).
The null coefficient in the last line uses the other two identities
in (4). All these values are real, while the original subtraction is
still the full complex one. Equations (5) and (19) express this
heavy leakage entirely in original neighboring-clock readings.

The explicit rooted spatial partner in the same heavy identity has
positive temporal block `1/2+lambda_s/lambda_r` and negative block
`-1/2-lambda_r/lambda_s`. Its coefficients cancel the transported
spatial contribution exactly:

\[
\begin{aligned}
&-\left[{\lambda_r^2+\lambda_s^2\over2\lambda_r\lambda_s}
          +{5\over4}\right]
 {\lambda_s\over\lambda_r+\lambda_s/2}
 +{1\over2}+{\lambda_s\over\lambda_r}=0,\\
&-\left[{\lambda_r^2+\lambda_s^2\over2\lambda_r\lambda_s}
          +{5\over4}\right]
 {-\lambda_r\over\lambda_s+\lambda_r/2}
 -{1\over2}-{\lambda_r\over\lambda_s}=0.
\end{aligned}
\tag{20}
\]

These are the original two coherent blocks, with their original signs
and rooted derivative order. In particular the spatial source's null
component has zero **combined** leakage in this heavy step. It must
not be charged once through the force and again through its explicit
partner. No assumption about its null coefficient is needed for this
exact cancellation.

Substituting the whole force identity in fact cancels the whole spatial
contribution and returns the original source
`(partial_0^c+3 gamma_0/4)chi^E`. Consequently (20) is an exact ordered
rearrangement and a way to preserve cancellations before inequalities.
It does not prove that the remaining transverse force/spatial
combination is small. That combination and the complete magnetic
heavy source must still be estimated in the original weight.

## 7. Quantitative use in the compensated sign criterion

The complete heavy residual and its electric determinant retain
[transverse], (10)--(14). Suppose an **actual proved source
decomposition**, with a constant coefficient `k`, writes its transverse
part as a complete remainder plus `k` times the heavy null factor
in (19). Suppose the original norm of that remainder is at most

\[
\epsilon
\left\{\frac{\det[G_+G+(\partial_0^c c_1)H]}{W}\right\}^{1/2},
\qquad\epsilon\ge0.
\tag{21}
\]

Then the actual compensated identity proves strict negativity whenever

\[
\begin{aligned}
&\left[\epsilon
 \left\{\frac{\det[G_+G+(\partial_0^c c_1)H]}{W}\right\}^{1/2}
 +|k|\left\{
 \|\partial_0^c\chi\|_{\mathrm{Ward}}^2+{9W\over16}
 -{\left(-[G_+^2-(\partial_0^c c_1)^2]
       +{3\over4}[G_+c_1+(\partial_0^c c_1)c_2]\right)^2\over W}
 \right\}^{1/2}\right]^2\\
&\qquad<
 \|\partial_0^c\chi\|_{\mathrm{Ward}}^2
 +{9\over4}\frac{\det[G_+G+(\partial_0^c c_1)H]}{W}.
\end{aligned}
\tag{22}
\]

The resulting upper bound for `P_N/Z_N^2` is exactly
`(left side minus right side)/3`. If the actual decomposition instead contains
the unweighted multiplier (6), replace the second square root in
(22) by the smaller of the square root in (9) and the right side of
(14). This supplies explicit reader-dependent leakage budgets rather
than assuming preservation of the null line.

Equation (22) is conditional on the complete original decomposition
and remainder estimate (21). A locally contracted CAR bound, a
different outer-cut norm, or an auxiliary trace cannot substitute for
them. Neither those conditions nor the reader-slope premise (1) is
proved at every prescribed `beta=4 log N` by the present calculation.
The physical sign target and reviewed score therefore remain unchanged.

## 8. Verification and November source discipline

The adjacent verifier checks the exact rational four-output multiplier,
the radical identity (11), equal eigenvalues, both heavy spatial
cancellations, the complete two-arc leakage and heavy-reader formulas,
and nonreal integrated source coefficients in full four-state native
fixtures. It preserves every Fock state and every output of those
declared finite models. The source fixture utilities are inherited from
the immutable previous verifier and attributed in the manifest; their
old tests are not rerun or counted as new assertions. No finite model
is an evaluation of the original Wilson integral.

The original November [Calibration.lean][calibration],
`SourceRead.TaperHol.test` and `Calibration.Transported`, keeps a marked
source and its vacuum density on the same run. The present estimate
retains exactly the original Majorana marked norm and its denominator;
no QCD mass theorem or determinant square-root convention is imported.
The source manifest records the immutable complete bytes, Git blobs and
SHA256 values. The receipt distinguishes finite replay from the
analytic all-pair inequalities proved above. No Lean verification is
asserted.

The executed command, from this directory with the complete immutable
source cache, is:

```sh
python3 -I -B verify_spectral_transport_leakage.py \
  --source-cache /workspace/scratch/5efe8a5d4b15/source-cache \
  --output spectral_transport_receipt.json
```

The replay passes **1,500 exact assertions** on 28 complete four-state,
four-output fixtures, including 24 positive definite and four semidefinite
Ward weights, 7,168 independent ordered Ward history pairs, nonreal
integrated coefficients in all 28 fixtures, and 12 nonvacuous finite
absorption cases with a nonzero heavy-leakage coefficient. All six source
files pass independent byte-length, SHA256 and Git-blob checks. These
counts describe the executed finite algebra and do not certify the
original all-cutoff sign.

[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/adc7d29c6d646b400995891e069f0dcb967f2a25/n1/research/november_b08_ward_sign_20261202/complete_density_transfer_identity.md
[transverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/null_reader_20261202/transverse_heavy_residual.md
[placement]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/null_reader_20261202/cross_review_source_placement.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
