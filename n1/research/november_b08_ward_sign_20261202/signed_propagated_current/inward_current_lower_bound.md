# Native inward-current lower bound for the fixed Ward weight

2 December 2026. Task `cliff40-16`, Issue 150, PR292. Human operator:
Li Botao. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/signed_slope_bridge`. The inward positivity observation was
independently derived by `/root/signed_pairing`; the quantitative
Wronskian-plus-midpoint bound below was derived by this author. The
coordinator independently derived its midpoint-only consequence.
Scientific input: `cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a`;
main instructions: `496b64b7c802cf87e13431a8b22630ea45a352a2`.

**Result.** The unchanged Ward matrix need not be positive. Nevertheless
its quadratic reading on the original current at every inward cut is
strictly positive. More precisely, with the original complete readers,

\[
\begin{gathered}
m=-\frac12,\qquad \beta=4\log N,\qquad
3\mid N,\quad N\ge36,\qquad t=N/3,\qquad t\le s\le N/2,\\
\boxed{\begin{aligned}
&G_+(t)c_2(s)+(\partial_0^cc_1(t))c_1(s)\\
&\quad\ge
c_1(s)\partial_0^cc_1(s)+c_2(s)G_+(s)
 +c_2(N/2)G_+\bigl(N/2-(s-t)\bigr)>0.
\end{aligned}}
\tag{1}
\end{gathered}
\]

The strict inequality in (1) concerns the entire right side. At
`s=t`, its second summand is zero and its first is the already proved
strict original Wronskian. At `s=N/2`, its first summand is zero and
its second equals the left side. The original Ward clock and its
matrix coefficients stay at `t` throughout.

For `s-t>=1`, a further explicit bound is

\[
\boxed{\begin{aligned}
&G_+(t)c_2(s)+(\partial_0^cc_1(t))c_1(s)\\
&\quad\ge c_1(s)\partial_0^cc_1(s)+c_2(s)G_+(s)
 +(s-t)c_2(N/2)\|\partial_0^c\chi\|_{N/2}^{2}>0.
\end{aligned}}
\tag{2}
\]

Every factor is a complete propagated original-current reading with
the original `N^3 Z_N` normalization. There is no replacement by a
free current or an unmarked Haar law. Half-integer cuts for odd N use
the existing positive-transfer interpolation, retaining total period N.

## 1. Source conventions and inherited input

The complete marked-current trace, coherent adjunction, folded energies
and all original spinor outputs are those of [the native reader-slope
proof][slope], equations (3)--(6). In particular, at a cut with
`h=N/2-s`,

\[
\begin{aligned}
c_2(s)&=\sum_j b_j\cosh(hE_j),&
c_1(s)&=\sum_j a_j\sinh(hE_j),\\
G_+(s)&=\sum_j b_j\sinh E_j\sinh(hE_j),&
\partial_0^cc_1(s)&=-\sum_j a_j\sinh E_j\cosh(hE_j),
\qquad b_j\ge|a_j|.
\end{aligned}
\tag{3}
\]

These are the original complete transition coefficients, not a chosen
spectral subset. Equal-energy terms remain with `E_j=0,a_j=0`.
Absolute convergence follows from the same neighboring-clock traces
as in the source. The midpoint original-current and derivative forms
are

\[
c_2(N/2)=\sum_j b_j>0,
\qquad
\|\partial_0^c\chi\|_{N/2}^{2}
=\sum_j b_j\sinh^2 E_j>0.
\tag{4}
\]

Their strictness at the stated mass and coupling is the actual
noncommutation theorem and endpoint domain audit in [slope], Sections
2 and 4. That proof also supplies the strict Wronskian at `s=t`.
Nonnegativity of the complete Wronskian at every `0<=s<=N/2` follows
from its inherited folded two-energy formula. No numerical spectral
gap is assumed here.

The corrected native spin frame is [frame]. This argument uses only
its complete coherent adjunction and the resulting scalar cone in (3).
It does not use the discarded orthogonality of a filled-state row
and its gamma-zero transform.

The November normalization donor is [Calibration.lean][calibration],
`SourceRead.TaperHol.test`, lines 99--105, and
`Calibration.Transported`, lines 167--171. Its marked/unmarked ratio
is evaluated on one carried run. Here both reader factors likewise
retain the same original signed vacuum. No Majorana endpoint sign
is imported from that QCD definition.

## 2. Exact positive difference of complete kernels

Substitute (3) at the original cut t and the inward cut s. The left
side of (1) is the sum of

\[
\sum_{i,j}(b_i b_j-a_i a_j)\sinh E_i
       \cosh((N/2-t)E_i)\sinh((N/2-s)E_j)
\tag{5}
\]

and

\[
\sum_{i,j}b_i b_j\sinh E_i
 \sinh((N/2-t)E_i-(N/2-s)E_j).
\tag{6}
\]

The coefficient in (5) is nonnegative. Since `s>=t`, (5) is at least
the same sum with t replaced by s. That is exactly the corresponding
term in the full Wronskian at s.

The diagonal part of (6) is
`sum_i b_i^2 sinh(E_i) sinh((s-t)E_i)`. For each unordered pair
`E_i<E_j`, add both original ordered terms before estimating them.
The addition formula gives exactly

\[
\begin{aligned}
&\sinh E_i\sinh((N/2-t)E_i-(N/2-s)E_j)\\
&\quad+\sinh E_j\sinh((N/2-t)E_j-(N/2-s)E_i)\\
={}&(\sinh E_i+\sinh E_j)
 \sinh\!\left(\frac{(s-t)(E_i+E_j)}2\right)
 \cosh\!\left(\frac{(N-t-s)(E_j-E_i)}2\right)\\
&+(\sinh E_j-\sinh E_i)
 \cosh\!\left(\frac{(s-t)(E_i+E_j)}2\right)
 \sinh\!\left(\frac{(N-t-s)(E_j-E_i)}2\right).
\end{aligned}
\tag{7}
\]

Subtract from (7) the original Wronskian kernel
`(sinh E_j-sinh E_i)sinh((N/2-s)(E_j-E_i))` and the two diagonal-clock
terms `sinh(E_i)sinh((s-t)E_i)+sinh(E_j)sinh((s-t)E_j)`.
The first line of the resulting difference is nonnegative because
`N-t-s>=s-t>=0` and cosh is increasing on nonnegative arguments.
The second line is nonnegative because

\[
\begin{aligned}
&\sinh\!\left(\frac{(N-t-s)(E_j-E_i)}2\right)
-\sinh\!\left(\frac{(s-t)(E_j-E_i)}2\right)\\
&\quad=2\sinh\!\left(\frac{(N/2-s)(E_j-E_i)}2\right)
          \cosh\!\left(\frac{(N/2-t)(E_j-E_i)}2\right)\\
&\quad\ge\sinh\bigl((N/2-s)(E_j-E_i)\bigr),
\end{aligned}
\tag{8}
\]

and the additional cosh factor in (7) is at least one. The
Wronskian contribution for this pair is exactly
`(sinh E_j-sinh E_i)sinh((N/2-s)(E_j-E_i))`; there is no extra factor
one half after the two ordered terms are combined.

Summing (5)--(8), including every diagonal and degenerate term,
therefore gives the Wronskian at s plus

\[
\sum_{i,j}b_i b_j\sinh E_i\sinh((s-t)E_i)
=c_2(N/2)G_+\bigl(N/2-(s-t)\bigr).
\tag{9}
\]

This proves (1). For `s>t`, noncommutation gives at least one positive
energy with positive b coefficient, so (9) is strictly positive.
The source proves strict W at `s=t`. For `s-t>=1`, convexity gives
`sinh((s-t)E)>= (s-t)sinh E`, proving (2).

## 3. Consequence for the opposite-cut scalar subtraction

Divide (1) by the positive complete propagated current norm `c_2(s)`.
The exact current-normalized bound is

\[
\boxed{\begin{aligned}
G_+(t)+(\partial_0^cc_1(t))\frac{c_1(s)}{c_2(s)}
\ge{}&G_+(s)+\frac{c_1(s)\partial_0^cc_1(s)}{c_2(s)}\\
&+\frac{c_2(N/2)}{c_2(s)}
G_+\bigl(N/2-(s-t)\bigr)>0.
\end{aligned}}
\tag{10}
\]

The coefficient of the squared absolute scalar in the full opposite-cut
null subtraction is precisely the left side of (1), by [refit],
equation (11). Consequently the complete Hermitian quadratic form,
restricted only to varying that one field-independent subtraction
coefficient, has a unique minimum even when the full Ward matrix is
indefinite. The exact minimizing coefficient and completed scalar
square from [refit], equation (12), remain valid for inward cuts.
All sources and all four output positions remain in that affine family.
This statement concerns the scalar dependence of a Hermitian form;
it does not assert that the form is a positive norm on arbitrary
changed sources.

The paired reader cut is `2t-s`. For every `t<=s<=N/2`, it obeys
`2t-s>=N/6>=6`, so the original four-step source columns still have
nonnegative surrounding transfer powers. The original pairing and
null identity are exactly preserved by [refit], equations (9)--(10).
No bounded inverse transfer is used.

## 4. Why the derivative term must still retain its sign

For the original derivative, the same frozen Ward form need not be
positive merely from `G_+>0` and `W>0`. This is the derivative term
in [the complete Ward identity][orientation], equation (23).
Expanding the complete folded sum with `h=N/2-t` gives exactly

\[
\begin{aligned}
&\langle\partial_0^c\chi,
 [G_+(t)I+(\partial_0^cc_1(t))\gamma_0]
 \partial_0^c\chi\rangle_t\\
={}&\sum_{i,j}(b_i b_j-a_i a_j)
 \sinh E_i\sinh^2 E_j\sinh(hE_i)\cosh(hE_j)\\
&-\sum_{E_i<E_j}a_i a_j\sinh E_i\sinh E_j
 (\sinh E_j-\sinh E_i)\sinh\bigl(h(E_j-E_i)\bigr).
\end{aligned}
\tag{11}
\]

The second line after the equality sign retains the complete signed
energy-spread term. In a complete two-mode finite transfer with two
nonzero transition gaps `log 4` and `log 16` and `a_i=b_i>0` on each
pair, the original Wronskian is strictly positive while (11) is

\[
-\sinh(\log4)\sinh(\log16)W
=-\frac{3825}{256}W<0.
\tag{12}
\]

The checker realizes both complete coherent orientations and all four
native outputs on all four Fock states, retains the ordinary full
partition and verifies a strictly positive complete four-reader Gram.
This is an exact finite-algebra diagnostic, not a Wilson gauge-field
counterexample. It explains why (1) justifies the scalar refit but
does not justify discarding the sign in (11).

## Verification and remaining estimate

The standard-library verifier computes the complete native four-spinor
traces and centered stencils before folding them. It checks (1), (2),
(7)--(11), both equality endpoints, the current-normalized bound,
complex source coefficients, equal-energy contributions, odd-period
midpoint interpolation and the exact diagnostic (12). It preserves
both independent ordered history sums when expanding quadratic
reader products. Every cited source is verified by byte length,
SHA256 and Git blob against the adjacent manifest.

Run:

```sh
python3 -I -B verify_inward_current_lower_bound.py \
  --source-cache /absolute/path/to/source-cache \
  --output inward_current_receipt.json
```

The author replay passed **6,005 exact assertions**, covering nine
complete native four-state, four-output models; 216 cut comparisons;
280 complete two-energy kernel cases; 528 independent ordered folded
history terms; all four periods `36,39,42,48`; and five immutable source
blobs. The analytic all-cutoff theorem is proved above, rather than
inferred from these finite cases.

This proves a lower bound for the complete opposite-cut scalar
coefficient using the propagated current. It does not bound the
remaining signed heavy-residual pairing strictly below the derivative
term. The actual sign `P_N(-1/2,4 log N)<0` and B08.3.3 remain open;
no score increment is asserted.

[slope]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/reader_slope_20261202/spectral_reader_slope.md
[frame]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/reader_slope_20261202/native_reader_frame_correction.md
[refit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c10364a0abfb281db807ac599dd32e61ef0a7814/n1/research/november_b08_ward_sign_20261202/opposite_cut_refit/full_opposite_cut_refit.md
[orientation]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/residual_gram_ward_orientation.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
