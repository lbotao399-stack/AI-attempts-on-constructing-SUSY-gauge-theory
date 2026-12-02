# Native lower bounds for the complete reader slope at the negative endpoint

Task `cliff40-16`, Issue 150, PR292, original Wilson–Majorana B08.3.3.
Human operator: 李博滔 / Li Botao. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/null_reader_algebra`, 2026-12-02. The original-clock bound
`G_+ >= W/(2 c_2)` and its two-energy proof were supplied by `/root`.
The instruction revision is main
`496b64b7c802cf87e13431a8b22630ea45a352a2`; the scientific input is
PR292 `36a8350b928c93aa84a1be1c319dff7405d2d341`. Distinct internal AI
review is recorded separately.

**Actual endpoint result.** For the complete original physical current,

\[
m=-\frac12,\qquad\beta=4\log N,
\qquad3\mid N,\quad N\ge36,\quad t=N/3,
\]

the native scalar slope satisfies the strictly positive bound

\[
\boxed{
G_+=-\partial_0^c c_2(t)
\ge\frac{c_1\partial_0^c c_1-c_2\partial_0^c c_2}{2c_2}
=\frac{W}{2c_2}>0.}
\tag{1}
\]

Every reading on the right is at the original `t=N/3`, with the same
period, source and signed physical normalization. No positive Ward
weight is assumed in this theorem. A second, independent lower bound
is a positive midpoint derivative form, displayed in (15) below.

The stronger condition needed by the earlier positive-weight residual
criterion has the explicit original-reader lower bound

\[
\boxed{
G_+-|\partial_0^c c_1|
\ge
-\frac6{N+6}
 \left(\frac{N-6}{N+6}\right)^{(N-6)/12}
 \sqrt{c_2^2-c_1^2}.}
\tag{2}
\]

The right side of (2) may be negative. Thus this note proves the scalar
slope is strictly positive at every required cutoff; it does not
declare the full Ward matrix positive or the Ward numerator negative.

**Inherited and new statements.** The complete spectral folding,
`G_+>=0`, the Wronskian inequality and its equality cases are inherited
from [the complete discrete Wronskian proof][wronskian]. Noncommutation
of the full current and strict Wronskian were proved in [the physical
strictness supplier][strict] on its stated small mass interval. Section 2
below audits and extends that proof to the present negative endpoint.
The original-clock bound (1), the explicit bound (2), the midpoint
derivative comparison and the finite positive commutator sum are the
additional estimates here. They do not use a quantitative four-reader
Gram floor.

## 1. Full original readers and adjunction

The physical transfer and complete two-step marked current are the
original ones of [the source theorem][source] and [the full-current
faithfulness proof][faithfulness]. In particular

\[
c_2(t)=\frac1{N^3 Z_N}\sum_a
 \operatorname{Tr}_{\mathrm{phys}}
 [T^{N-t-2}T_{\chi_a}^{\dagger}T^{t-2}T_{\chi_a}],
\tag{3}
\]

and `c_1` has the original `gamma_0` between the two output spinors.
The complete coherent adjunction is

\[
T_{\chi_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi_b}.
\tag{4}
\]

The matrix `-C gamma_0` is unitary and anticommutes with `gamma_0`
in the original real native frame, which is kept throughout this
calculation. A frame change must also transform the entire coherent
source and its adjunction rule. No source row from a different frame
is substituted into (4).

The folded coefficients `a_j,b_j`, the complete absolute transition
energies `E_j`, and `h=N/2-t` retain precisely their definitions in
[wronskian], equations (11)--(14). Explicitly, for an unordered pair
with `lambda_r>lambda_s`,

\[
\begin{aligned}
b_j&=\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3 Z_N}
 \langle r|T_\chi|s\rangle^{\dagger}\langle r|T_\chi|s\rangle,\\
a_j&=-\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3 Z_N}
 \langle r|T_\chi|s\rangle^{\dagger}\gamma_0\langle r|T_\chi|s\rangle,
\qquad E_j=\log(\lambda_r/\lambda_s).
\end{aligned}
\tag{5}
\]

The matrix element in (5) is the whole original four-spinor. Its reverse
is fixed by (4), with the same ordinary square and the opposite
`gamma_0` square. Equal-eigenvalue contributions are retained with
`E_j=0`, `a_j=0`, and their full nonnegative squared coefficient.
Consequently the exact inherited equations are

\[
\begin{aligned}
c_2(t)&=\sum_j b_j\cosh(hE_j),&
c_1(t)&=\sum_j a_j\sinh(hE_j),& b_j&\ge|a_j|,\\
G_+&=\sum_j b_j\sinh E_j\sinh(hE_j),&
\partial_0^c c_1&=-\sum_j a_j\sinh E_j\cosh(hE_j).
\end{aligned}
\tag{6}
\]

Both thermal orientations and the complete physical transfer spectrum
are present. The factor in the centered derivative is `sinh(E_j)`.
The original neighboring-clock traces justify absolute convergence.
Explicitly,
`sum_j b_j sinh(E_j) cosh(h E_j) <= c_2(t-1)` and
`sum_j b_j sinh(h E_j) <= c_2(t)`, since each positive scalar
term is bounded by the corresponding hyperbolic cosine. These finite
original traces also bound the products used in (12).
Nonnegative sums and their products below can therefore be interchanged
by monotone convergence; the signed sums are dominated by those complete
positive sums. No spectral subset replaces the physical current.

## 2. Actual strictness at the negative endpoint

The small mass interval in the statement of [strict] is not used as a
numerical smallness assumption in its proof. We check each relevant
domain condition before extending that result.

At `m=-1/2`, the original hopping parameter and full spatial matrix obey

\[
\kappa=\frac17,\qquad
0<\kappa<\frac16,\qquad
\frac17 I\preceq B\preceq\frac{13}{7}I.
\tag{7}
\]

Thus the original full Gaussian density and its real-link inverse
remain smooth and bounded on the complete compact link space. The
Wilson convolution is smooth and injective for every positive beta,
by its strictly positive character coefficients. The source theorem's
coherent order, the full first-order expression in [faithfulness], and
the removal of common smoothing factors require exactly these
conditions. They remain valid at (7). The polynomial-preimage argument
in [strict], Section 4, requires positivity of the same finite
character coefficients, not a small mass interval.

For the holomorphic test used there, the other mass condition is
`4+2m>2`. At the present endpoint it reads `3>2`. The original pole
equation and its positive root become

\[
z^2+z^{-2}=3,\qquad
z=\frac{1+\sqrt5}{2}>1,\qquad
1-\frac17(z^2+z^{-2}+4)=0.
\tag{8}
\]

The derivative of this denominator is
`-(2/7)(z-z^(-3))`, which is nonzero. All original nonzero momenta
remain regular at (8): the imaginary part requires `sin(p_1)=0`;
`p_1=pi` cannot give the pole; and `p_1=0` requires the other two
momenta to vanish. The third color is regular because `6/7<1`.
This is the full-mode argument from [strict], Section 7, with its
conditions verified at the requested endpoint.

The physical polynomial test is the original based spatial Polyakov
loop times the complete four-leaf `F_12`, contracted with the canonical
creation row and the full Fock vacuum. It vanishes identically along
the homogeneous flat complex family. All zero-order density, magnetic
and cubic terms therefore have zero value **on this test**, while
their terms remain in the operator. The complete differentiated clover
and both charged colors give the pole coefficient in [strict], (17).
At `beta=4 log N` it is exactly

\[
\boxed{
\frac{\sqrt5}{7N^3\log N}
\left[
 \left(\frac{1+\sqrt5}{2}\right)^{2N}
 -\left(\frac{\sqrt5-1}{2}\right)^{2N}
\right](\gamma_0\gamma_2)_{ab}\ne0.}
\tag{9}
\]

The two original canonical input labels and the entire output spinor
remain. The other coherent order gives a two-fermion state with zero
vacuum matrix element, as evaluated explicitly in the donor. This is
evaluation of a full-source matrix element on a physical test vector,
not removal of any physical Fock state or field. The complex family
tests an operator identity; the original integration contour stays real.

The contradiction with holomorphic Wilson convolution in [strict],
Sections 4--7, consequently excludes
`T T_chi = exp(plus or minus E gamma_0) T_chi T` for every `E>=0`
at the present endpoint. Its `E=0` case excludes commutation. The
inherited complete equality classification then gives

\[
\boxed{[T,T_\chi]\ne0,\qquad W>0.}
\tag{10}
\]

The same argument only requires `m>-1`, but the conclusion used here
is the precise endpoint in the statement. No analytic estimate of a
real Hilbert-space norm is extracted from the complex residue (9).
In particular (9) is not declared a cutoff-uniform numerical rate.

Nonzero `T_chi`, complete adjunction, and both thermal orientations also
give the strict original-current inequality

\[
c_2(t)-|c_1(t)|
\ge\sum_j b_j e^{-hE_j}>0.
\tag{11}
\]

This is the same argument as [faithfulness], Section 5; it does not
require the four-reader quantitative coercivity calculation.

## 3. A lower bound using only the original-clock Wronskian

First bound the absolute product in (6) by the two complete unsigned
sums. The difference from `c_2 G_+` can be evaluated exactly:

\[
\begin{aligned}
&c_2G_+
-\left(\sum_i b_i\sinh(hE_i)\right)
 \left(\sum_j b_j\sinh E_j\cosh(hE_j)\right)\\
&\quad=\sum_{E_i<E_j}
 b_i b_j(\sinh E_j-\sinh E_i)
 \sinh\bigl(h(E_j-E_i)\bigr)\ge0.
\end{aligned}
\tag{12}
\]

The diagonal terms cancel. Combining the two ordered off-diagonal
terms gives exactly the coefficient in (12); there is no extra
factor one half. All zero-energy and degenerate terms remain.
Thus

\[
|c_1\partial_0^c c_1|\le c_2G_+,
\qquad
0<W=c_2G_++c_1\partial_0^c c_1\le2c_2G_+.
\tag{13}
\]

Divide by the strictly positive `2 c_2` from (11). This proves (1)
without assuming `G_+>0` or a positive Ward matrix. The positive
Wronskian used in (13) has the independent physical proof of Section 2.
The result supplies a native lower bound in the original measured
readers; it does not evaluate their size as a function of the cutoff.

## 4. A strictly positive midpoint derivative lower form

For `h=N/6>=6` and every `E>=0`, convexity of `sinh` gives
`sinh(hE)>=h sinh(E)`. Apply this directly to the entire nonnegative
slope sum in (6). The midpoint form is defined by the same positive
transfer and the original centered four-step marked derivative:

\[
\begin{aligned}
T_{\partial_0^c\chi_a}^{(4)}
&=\frac12[T^2,T_{\chi_a}],\\
\|\partial_0^c\chi\|_{N/2}^2
&=\frac1{N^3Z_N}\sum_a
 \operatorname{Tr}_{\mathrm{phys}}
 \left[T^{N/2-4}(T_{\partial_0^c\chi_a}^{(4)})^\dagger
       T^{N/2-4}T_{\partial_0^c\chi_a}^{(4)}\right]
 =\sum_j b_j\sinh^2E_j.
\end{aligned}
\tag{14}
\]

Every source and the total period in (14) are unchanged. When N is odd,
the displayed positive powers of T define an auxiliary midpoint
quadratic form by functional calculus. This is not a new physical
integer-time current or a change of the Ward clock `t=N/3`.
The squared-trace exponents are positive throughout the stated domain.
The result is

\[
\boxed{
G_+(N/3)\ge\frac N6\|\partial_0^c\chi\|_{N/2}^2>0.}
\tag{15}
\]

The last inequality follows from (10). A positive transfer has
`[T^2,T_chi]=0` exactly when `[T,T_chi]=0`, as follows from its complete
eigenbasis and the strictly positive eigenvalues. Positive surrounding
transfer powers cannot annihilate the nonzero derivative mark.

Equivalently, with the same midpoint interpolation of (3),

\[
G_+(N/3)\ge\frac N{24}
\left[c_2(N/2+2)+c_2(N/2-2)-2c_2(N/2)\right]>0.
\tag{16}
\]

Equation (16) is a complete original-source comparison, with no
different source-normalization factor.

## 5. Exact finite sum of full thermal commutator squares

An additional exact identity makes the native positive supplier
explicit without logarithms. For the physical integer `t=N/3`,

\[
\begin{aligned}
G_+={1\over4N^3Z_N}\sum_a\Bigg[&
 \left\|T^{(N-t-3)/2}[T,T_{\chi_a}]T^{(t-3)/2}\right\|_2^2\\
&+\left\|T^{(t-3)/2}[T,T_{\chi_a}]T^{(N-t-3)/2}\right\|_2^2\\
&+2\sum_{j=1}^{N-2t-1}
 \left\|T^{(N-t-3-j)/2}[T,T_{\chi_a}]
              T^{(t-3+j)/2}\right\|_2^2\Bigg].
\end{aligned}
\tag{17}
\]

The norm `||.||_2` is the complete physical Hilbert--Schmidt norm.
The surrounding powers in each squared trace total `N-6`; the two
commutator marks contain the six remaining transfer steps.
The divisor is the original `N^3 Z_N`.

To prove (17), first combine each ordered spectral term with its
reverse using (4). This ordered symmetrization is essential. Its
scalar numerator is then

\[
\begin{aligned}
&(\lambda_r^2-\lambda_s^2)
 (\lambda_r^{N-2t}-\lambda_s^{N-2t})\\
&=(\lambda_r-\lambda_s)^2
 \left[\lambda_r^{N-2t}+\lambda_s^{N-2t}
 +2\sum_{j=1}^{N-2t-1}
    \lambda_r^{N-2t-j}\lambda_s^j\right].
\end{aligned}
\tag{18}
\]

The prefactor is `1/4`, and the common remaining weight is
`(lambda_r lambda_s)^(t-3)`. These are exactly the complete squared
norms in (17). Equal eigenvalues vanish on both sides without a
division. Every surrounding exponent is positive at the required
cutoffs. Formula (17) proves positivity directly and can accept a
future quantitative lower estimate of one complete commutator form.
At least one original output has a nonzero commutator, so every
thermal expression after summing all outputs is strictly positive.
The strictness proof gives no explicit numerical rate for these forms.

## 6. An explicit lower bound for the stronger signed reader slope

The full cone in (6) gives

\[
\begin{aligned}
G_+-|\partial_0^c c_1|
&\ge\sum_j b_j\sinh E_j
       [\sinh(hE_j)-\cosh(hE_j)]\\
&=-\sum_j b_j\sinh E_j\,e^{-hE_j}.
\end{aligned}
\tag{19}
\]

For `h>1`, differentiation of the scalar function gives
`e^(-hE)[cosh(E)-h sinh(E)]`. Its unique positive maximum occurs at
`tanh(E)=1/h`, with exact value

\[
\frac{(h-1)^{(h-1)/2}}{(h+1)^{(h+1)/2}}
=\frac6{N+6}
 \left(\frac{N-6}{N+6}\right)^{(N-6)/12}.
\tag{20}
\]

The zero-energy terms remain harmless. Since `sum_j b_j=c_2(N/2)`,

\[
\boxed{
G_+-|\partial_0^c c_1|
\ge-\frac6{N+6}
 \left(\frac{N-6}{N+6}\right)^{(N-6)/12}c_2(N/2).}
\tag{21}
\]

The coefficient is the sharp scalar envelope for the complete
adjunction class; this is not a claim that the original interacting
current attains it. The midpoint can be eliminated from the stated
bound using the exact full-source inequality

\[
\begin{aligned}
c_2(t)^2-c_1(t)^2
&\ge
 \left(\sum_j b_j\cosh(hE_j)\right)^2
 -\left(\sum_j b_j\sinh(hE_j)\right)^2\\
&=\sum_{i,j}b_i b_j\cosh\bigl(h(E_i-E_j)\bigr)
\ge\left(\sum_j b_j\right)^2=c_2(N/2)^2.
\end{aligned}
\tag{22}
\]

Combining (21)--(22) proves (2), entirely in original-clock readers.
In particular any negative part of the reader slope has the displayed
explicit bound. These equations do not establish its sign.

The exact outstanding requirement is positivity of **both** complete
signed sums

\[
G_+\pm\partial_0^c c_1
=\frac12\sum_j\sinh E_j
 \left[(b_j\mp a_j)e^{hE_j}
       -(b_j\pm a_j)e^{-hE_j}\right].
\tag{23}
\]

The coefficient pairs `b_j-a_j` and `b_j+a_j` are nonnegative, but
their forward and reverse weights in (23) differ. Native adjunction
by itself supplies no lower comparison between those two complete
weighted sums. An individual fully polarized pair has
`|partial_0^c c_1|>G_+` at finite period. Adding a small opposite
orientation makes W strictly positive without necessarily changing
that inequality. Thus neither (1), strict W, nor faithful full-current
norms imply the stronger Ward-matrix positivity.

## 7. Verification, original source scope and remaining criterion

The adjacent exact verifier checks the native full Clifford adjunction,
the complete centered stencils, (12), (17)--(18), midpoint bounds,
the exact maximum in (20), the endpoint pole algebra, and the full
original-reader inequalities. Its finite examples retain every state
of their declared Fock space, all four native outputs, both arcs and
independent ordered histories. They distinguish a positive, zero and
negative stronger slope while retaining positive scalar slope and
strict Wronskian; they are not Wilson gauge-field counterexamples.

Every primary source is pinned in the adjacent manifest and checked
by byte length, SHA256 and Git blob. The November
[Calibration.lean][calibration], `SourceRead.TaperHol.test` and
`Calibration.Transported`, requires the actual marked density and its
unmarked density on the same run. All traces here retain that
normalization discipline for the original Majorana law. No QCD
critical-mass claim, absolute Pfaffian replacement, formal Lean proof,
or interacting gauge quadrature is imported.

The original scalar reader slope is now proved strictly positive at
the negative endpoint, with lower bounds (1), (15) and (17). The
stronger two-reader slope and the complete signed Ward numerator
remain unproved. No score increment or altered acceptance criterion
is claimed.

The executed replay command, from this directory, is:

```sh
python3 -I -B verify_spectral_reader_slope.py \
  --source-cache /workspace/scratch/5efe8a5d4b15/source-cache \
  --output spectral_reader_slope_receipt.json
```

The replay passes **1,151 exact assertions** on 19 complete native
four-state, four-output fixtures and 4,864 independent ordered
Wronskian history pairs. It includes six odd-period midpoint cases,
three complex mixed-spinor cases, eighteen noncommuting currents and
one commuting current. Six fixtures have a negative stronger reader
slope despite strict W and scalar slope; nine have a positive stronger
slope and four a zero stronger slope. All five immutable source files
pass byte-length, SHA256 and Git-blob checks. The analytic physical
strictness and all-cutoff inequalities are proved above; these finite
checks support their algebra and stated limitations.

[wronskian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_momentum_gram_20261129/signed/inputs/physical_current_discrete_wronskian.md
[strict]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md
[faithfulness]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f93e673a00254e362fda297b2ba8ff8b993837d1/n1/research/cliff40_20261126/15/b08_running_domain/signal/full_physical_chi_faithfulness.md
[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
