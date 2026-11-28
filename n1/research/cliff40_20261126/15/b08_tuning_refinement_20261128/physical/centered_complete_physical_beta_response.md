# Centered Wilson kinetic marks and complete physical coupling responses

27 November 2026, America/Los_Angeles; 28 November 2026 UTC.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/independent_science`. Issue 149, task `cliff40-15`, PR 166.
Exact scientific input: `1f014a7797c1b7c8b9208652b4343c710bf8ae8f`.

This note proves a new unconditional bound for the original complete
physical coupling derivatives. It does not assert an interacting
endpoint sign, an admissible mass zero or trajectory completion.
No score or metadata is changed here.

The author derived the centered kinetic estimate and its application
to the original complete source budget. Coordinating `/root`
independently checked the Bessel integral, Riccati comparison and
constant, requested the complete marked-source application, and
suggested the integrated full heat-operator comparison in (17b).
Distinct whole-proof review is recorded separately. This is internal
AI scientific work, not an external human or formal proof-system review.

## 1. Original domain and new actual-model bound

Retain every original compact SU(2) link, adjoint Majorana variable,
clover leaf, spinor output, physical Gauss condition and original
signed normalization. Space remains periodic and gluino time remains
antiperiodic. Use the original domain and notation of
[the complete response theorem][response]:

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
\beta=4/g^2\ge4,\quad |m|\le1/2592,
\tag{1}
\]

\[
\begin{aligned}
b&=\beta+\frac1N\log\frac{Z_{\rm abs}}{Z_m},\\
\beta\le b
&\le\beta+\frac6{N(1+m)}
 +\frac{12N^3\max(0,-m)}{1+m}.
\end{aligned}
\tag{2}
\]

Here `Z_m` is the original positive physical partition, also denoted
`Z_N` in the original Ward prescription. The absolute-Pfaffian
integral is used only in the proved upper price (2).

The new complete physical estimate, with the original mass fixed, is

\[
\boxed{
\max_{i=1,2}\{
|\partial_\beta c_i|,|\partial_\beta s_i|,
|\partial_\beta\tau_i|\}
\le2^{46}N^7\left(\frac b\beta\right)^4.}
\tag{3}
\]

The earlier estimate remains valid. Keeping the better of the two
therefore gives the stronger combined bound

\[
\boxed{\begin{aligned}
\max_{i=1,2}\{
|\partial_\beta c_i|,|\partial_\beta s_i|,
|\partial_\beta\tau_i|\}
\le N^7\left(\frac b\beta\right)^2
\min\left\{
2^{41}\left(\beta+\frac b\beta\right),
2^{46}\left(\frac b\beta\right)^2
\right\}.
\end{aligned}}
\tag{4}
\]

All sources and their derivatives in (3)–(4) are the actual, completely
integrated original sources. Every kinetic, spatial, temporal-current
and normalization mark is retained. Section 5 also includes the
complete cubic Ward defect and the original quadratic determinants.

## 2. Exact logarithmic derivative of every Wilson character coefficient

For each original SU(2) label `l=0,1,2,...`, the one-bond kinetic
eigenvalue is already defined in [the response theorem, equation (5)][response]:

\[
\lambda_l(\beta)=\frac{2e^{-\beta}I_{l+1}(\beta)}\beta.
\tag{5}
\]

The modified Bessel functions in that formula have the complete
positive series

\[
I_n(\beta)=\sum_{k=0}^{\infty}
\frac{(\beta/2)^{n+2k}}{k!(n+k)!}
\qquad(n=0,1,2,\ldots).
\tag{6}
\]

Termwise differentiation on compact positive beta intervals proves
their differential equation and the identities

\[
I_n''+\beta^{-1}I_n'
 -(1+n^2\beta^{-2})I_n=0,
\qquad I_0'=I_1,
\qquad I_1'=I_0-\beta^{-1}I_1.
\tag{7}
\]

Applying the two differential equations to their complete quotient
gives exactly

\[
\frac{d}{d\beta}
\left[\beta I_1(\beta)^2\frac{d}{d\beta}
              \frac{I_{l+1}(\beta)}{I_1(\beta)}\right]
=\frac{l(l+2)}\beta I_1(\beta)^2
              \frac{I_{l+1}(\beta)}{I_1(\beta)}.
\tag{8}
\]

The bracket on the left tends to zero as beta decreases to zero,
directly from (6). Its derivative is nonnegative. Thus the quotient
in (8) is nondecreasing; for `l>0` it is strictly increasing. Integrate
(8) from zero to beta and bound its positive quotient at the interior
point by the quotient at beta. Since the common factors in (5)
cancel, this proves

\[
\begin{aligned}
0\le\partial_\beta\log\frac{\lambda_l}{\lambda_0}
&\le\frac{l(l+2)}{\beta I_1(\beta)^2}
       \int_0^\beta\frac{I_1(s)^2}{s}\,ds\\
&=\frac{l(l+2)}{2\beta}
\left[\left(\frac{I_0(\beta)}{I_1(\beta)}\right)^2
       -1-\frac1{I_1(\beta)^2}\right].
\end{aligned}
\tag{9}
\]

The integral equality follows from the exact derivative

\[
\frac{d}{d\beta}(I_0^2-I_1^2)=\frac{2I_1^2}{\beta},
\qquad I_0(0)^2-I_1(0)^2=1.
\tag{10}
\]

No high-representation tail has been removed. Equations (8)–(10)
hold for every original label.

## 3. An explicit rational upper constant

The quotient `I_1/I_0` satisfies, again by (7),

\[
\left(\frac{I_1}{I_0}\right)'
=1-\frac1\beta\frac{I_1}{I_0}
 -\left(\frac{I_1}{I_0}\right)^2.
\tag{11}
\]

The following positive comparison function is a strict subsolution
of this scalar equation for every beta greater than zero:

\[
\frac{\beta}{\tfrac12+\sqrt{\beta^2+\tfrac94}}.
\tag{12}
\]

Indeed its derivative and the right side of (11), evaluated at (12),
are respectively

\[
\frac{\tfrac12+\tfrac9{4\sqrt{\beta^2+9/4}}}
     {(\tfrac12+\sqrt{\beta^2+9/4})^2}
\quad\hbox{and}\quad
\frac{2}{(\tfrac12+\sqrt{\beta^2+9/4})^2}.
\tag{13}
\]

The first is strictly smaller because `sqrt(beta^2+9/4)>3/2`.
The exact series at zero gives

\[
\lim_{\beta\downarrow0}\frac1{\beta^3}
\left[
\frac{I_1(\beta)}{I_0(\beta)}
-\frac{\beta}{\tfrac12+\sqrt{\beta^2+9/4}}
\right]=\frac1{48}>0.
\tag{14}
\]

A first crossing from positive difference to a nonpositive one is
impossible by (11)–(13). Consequently

\[
\frac{I_0(\beta)}{I_1(\beta)}
\le\frac{\tfrac12+\sqrt{\beta^2+9/4}}\beta.
\tag{15}
\]

Substitute this in (9), retain a valid upper bound by removing only
the negative scalar `-I_1^{-2}`, and use
`sqrt(beta^2+9/4) <= beta+9/(8 beta)`. The complete result is

\[
\begin{aligned}
\partial_\beta\log\frac{\lambda_l}{\lambda_0}
&\le\frac{l(l+2)}{2\beta^3}
       \left(\frac52+\sqrt{\beta^2+\frac94}\right)\\
&\le\frac{l(l+2)}{\beta^2}
       \left(\frac12+\frac5{4\beta}+\frac9{16\beta^2}\right)\\
&\le\frac{217}{256\beta^2}l(l+2),
\qquad \beta\ge4.
\end{aligned}
\tag{16}
\]

In particular the new all-label estimate is

\[
\boxed{
0\le\partial_\beta\log\frac{\lambda_l(\beta)}{\lambda_0(\beta)}
\le\frac{217}{256\beta^2}l(l+2).}
\tag{17}
\]

The left side is zero for `l=0`. The symbol `lambda_0` here means
the original one-bond coefficient at the trivial character. It is
not a physical transfer ground-state eigenvalue or an interacting
mass gap.

There is also an exact integrated consequence. For each fixed label,
`I_{l+1}(beta)/I_1(beta)` tends to one as beta increases without bound.
This follows directly from the original one-bond character integral:
the normalized Wilson weight concentrates at the identity, where the
character divided by its dimension equals one. To check concentration
without a formal expansion, for any positive integer `j` one has

\[
\frac{
\displaystyle\int_{1-\operatorname{tr}U/2\ge1/j}
 e^{-\beta(1-\operatorname{tr}U/2)}\,dU}
{\displaystyle\int e^{-\beta(1-\operatorname{tr}U/2)}\,dU}
\le
\frac{e^{-\beta/(2j)}}
 {\displaystyle\int_{1-\operatorname{tr}U/2\le1/(2j)}dU}
\longrightarrow0.
\tag{17a}
\]

The Haar measure in the denominator is positive. The complete character
is bounded by its dimension, so continuity proves the claimed limit.
Integrating (17) from beta to infinity gives, for every label, and then
for the complete product over all spatial bonds,

\[
\boxed{\begin{aligned}
e^{-217l(l+2)/(256\beta)}
&\le\frac{I_{l+1}(\beta)}{I_1(\beta)}\le1,\\
\exp\left[-\frac{217}{64\beta}
            \sum_{\text{spatial bonds}}\mathrm{Casimir}\right]
&\le\frac{K}{\lambda_0^{3N^3}}\le I.
\end{aligned}}
\tag{17b}
\]

The second line is positive operator order on the full space and on
the original physical space. It uses the exact eigenvalue
`l(l+2)/4` of each original Casimir. Every original representation
remains; the heat operator is a comparison, not a replacement for
the Wilson kinetic operator or the field law.

## 4. Complete physical centering and its sixteenth moment

The original kinetic convolution is the product over `3N^3` spatial
bonds. Factor out the known positive scalar `lambda_0^(3N^3)` from
every full kinetic slab. Equivalently, in the complete operator word
use `K/lambda_0^(3N^3)` and keep its scalar factor explicitly.
Each kinetic half contributes the corresponding half power.

Every complete period-N numerator and the original partition contain
exactly N kinetic slabs. Their common scalar factor is therefore

\[
\lambda_0(\beta)^{3N^4}.
\tag{18}
\]

This includes both complete two-step current marks. It also includes
the padded four-step marks: a two-step mark acquires the second power
of the one-slab factor, while `T T_chi T` and the complete centered
commutator mark acquire the fourth power. Their complementary
transfer powers restore exactly N slabs. The same count holds for
the complete Ward-defect mark by its integrated four-step identity.

Thus (18) cancels exactly from every original normalized readout,
from the normalized physical state, and from the ratio
`Z_abs/Z_m`. This is an algebraic rewriting of the original full
thermal word, not a change of the compact law, field, source or
partition prescription. Differentiating the canceled factor gives
the identical term `3N^4 partial_beta log lambda_0` in numerator and
partition, so it cancels in every connected normalized derivative.
It also cancels before partition division in each `c_2`-normalized
endpoint ratio.

Use the original kinetic-centered physical state of [the response
theorem, equation (4)][response],

\[
T=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
\rho=T^N/Z_m.
\tag{19}
\]

The centering just described leaves this `rho` unchanged. The new
half-kinetic mark is the complete selfadjoint operator

\[
\frac12\partial_\beta\log
           \frac{K}{\lambda_0^{3N^3}}.
\tag{20}
\]

Its eigenvalue on every full joint Casimir label is the sum of one
half of (17) over all spatial bonds. The mark commutes with the
original left and right gauge derivatives, and with every canonical
fermion row, exactly as the earlier uncentered kinetic mark did.
It is still an unbounded operator; no uniform operator-norm bound
is asserted.

The positive moment notation `||A||_{rho,p}` is inherited from the
response theorem: its pth power is `Tr rho |A|^p`. The already proved
complete physical Casimir estimate, with `p=32`, gives on each bond

\[
\operatorname{Tr}\rho(l+1)^{32}
\le3(160b)^{32}.
\tag{21}
\]

Here the label denotes the original full Casimir functional calculus;
all representations remain. Since `l(l+2) <= (l+1)^2` and
`3^(1/16)<2`, the sixteenth moment of one half of (17) is bounded by

\[
\frac{217}{512\beta^2}
 \left[3(160b)^{32}\right]^{1/16}
\le21700\left(\frac b\beta\right)^2.
\tag{22}
\]

The bond Casimirs commute. The scalar triangle inequality in their
complete positive joint spectral measure, without requiring that
`rho` commute with the source insertions, now yields

\[
\boxed{
\left\|\frac12\partial_\beta\log
              \frac{K}{\lambda_0^{3N^3}}\right\|_{\rho,16}
\le65100N^3\left(\frac b\beta\right)^2.}
\tag{23}
\]

This is an actual complete physical moment estimate. It imports no
interacting signal lower bound and no positive spacetime Pfaffian
assumption on the negative mass part of the cap.

## 5. Every original source, normalization and cubic-defect mark

The source placement and weighted Holder argument of [the complete
response theorem, sections 3–6][response] apply to (20): the mark
has the same commutation and moment properties needed there. In
particular the complete electric primitive is differentiated in its
original order, retaining both temporal halves and the derivative
of the complete coherent coefficient.

For one original local current pair, the unchanged source budget is
`(2^14 b/beta)^2`. The full derivative counts are:

| Original contribution | Price multiplying that pair budget |
|---|---:|
| All kinetic halves in the numerator | `2N` times the moment in (23) |
| All spatial multiplications in the numerator | `6N^4` |
| Both source-location density commutators | `2` |
| Explicit `1/beta` in both electric primitives | `2/beta` |
| Complete partition derivative | `2N` times (23), plus `6N^4` |

The two extra density-commutator terms contain the original
`D partial_beta log v`; their per-source price is at most
`144/[beta sqrt(1+m)] <= 72`, already absorbed into one full
current budget. They are retained even though the bare clover
polynomial has no explicit beta dependence.

The sum of all five rows, using `2+2/beta <= N^4`, is at most

\[
\begin{aligned}
&\left[
4N\left\|\frac12\partial_\beta\log
                  \frac{K}{\lambda_0^{3N^3}}\right\|_{\rho,16}
 +13N^4\right]
\left(2^{14}\frac b\beta\right)^2\\
&\quad\le(4\cdot65100+13)N^4
                 \left(\frac b\beta\right)^2
                 2^{28}\left(\frac b\beta\right)^2\\
&\quad=260413\cdot2^{28}N^4\left(\frac b\beta\right)^4\\
&\quad<2^{46}N^4\left(\frac b\beta\right)^4,
\qquad 260413<262144=2^{18}.
\end{aligned}
\tag{24}
\]

The original spatially summed sink contributes exactly `N^3`.
Both centered-difference coefficients have total absolute value one.
All spinor and color factors are already contained in the inherited
full source budget. This proves (3) on the entire domain (1).

The original cubic defect is also included. The complete physical
strip identity and its original mixed readouts are

\[
T_{B_0}^{(4)}=-T_{\partial_0^cS_0}^{(4)}-mT_\chi^{(4)},
\qquad b_i=-s_i-mc_i.
\tag{25}
\]

These are identities after the full physical strip integration,
proved with all linear and cubic terms in [the defect theorem][defect].
Differentiate the entire identity at fixed original mass. Its left
side includes the original explicit cubic coefficient `g^2/4=1/beta`,
whose derivative is `-1/beta^2`, as well as every kinetic, spatial
and coherent normalization derivative. Its right side gives

\[
\boxed{
|\partial_\beta b_i|
\le\frac{2593}{2592}\,2^{46}N^7
           \left(\frac b\beta\right)^4
<2^{47}N^7\left(\frac b\beta\right)^4.}
\tag{26}
\]

No unintegrated cubic polynomial has been replaced by a lower-degree
one; the identity is used only for the complete separated physical
readouts and their derivatives.

The unchanged source value budget is
`max_i{|c_i|,|s_i|,|tau_i|} <= 2^28 N^3(b/beta)^2`.
Each derivative of either original quadratic expression contains
four products. Hence

\[
\boxed{\begin{aligned}
|\partial_\beta(c_1\tau_2-c_2\tau_1)|,
\quad
\left|\partial_\beta\frac{P}{Z_N^2}\right|,
\quad
|\partial_\beta(c_1b_2-c_2b_1)|
&\le2^{76}N^{10}\left(\frac b\beta\right)^6.
\end{aligned}}
\tag{27}
\]

For the third expression use the exact identity
`c_1 b_2-c_2 b_1=-(c_1 s_2-c_2 s_1)` before differentiation;
the explicit mass terms cancel. Products in (27) remain products
of independent complete original integrations.

## 6. Explicit original endpoint and running-coupling prices

At the two unchanged bare mass endpoints, substitution in (2) gives

\[
\begin{array}{c|c}
\text{Original mass}&\text{Upper bound on }b/\beta\\\hline
\displaystyle m=\frac1{2592}
&\displaystyle 1+\frac{15552}{2593N\beta}\\[2mm]
\displaystyle m=-\frac1{2592}
&\displaystyle 1+\frac{15552+12N^4}{2591N\beta}.
\end{array}
\tag{28}
\]

On the actual prescribed running coupling, with fixed `K_0>0` and
`log N >= K_0`, these become

\[
\beta_N=\frac{4\log N}{K_0},\qquad
\begin{array}{c|c}
\displaystyle m=\frac1{2592}
&\displaystyle \frac b\beta\le
1+\frac{3888K_0}{2593N\log N}\\[2mm]
\displaystyle m=-\frac1{2592}
&\displaystyle \frac b\beta\le
1+\frac{K_0(3N^4+3888)}{2591N\log N}.
\end{array}
\tag{29}
\]

Inserting either displayed complete expression into (3), (26), or
(27) is an unconditional cutoff-explicit physical bound at that
endpoint. The negative-endpoint price remains large; no average-sign
or critical-trajectory assumption improves it in this theorem.

There is a strict improvement over the earlier full derivative
budget throughout the nonnegative part of the cap once `beta>=32`.
Indeed (2) gives `1 <= b/beta <= 193/192`, and

\[
32\left(\frac b\beta\right)^2
\le32\left(\frac{193}{192}\right)^2
=\frac{37249}{1152}<33
\le\beta+\frac b\beta.
\tag{30}
\]

On the entire nonnegative cap, already for `beta>=4`, one also has
the beta-independent upper estimate

\[
\max_i\{|\partial_\beta c_i|,|\partial_\beta s_i|,
                         |\partial_\beta\tau_i|\}
\le2^{46}\left(\frac{25}{24}\right)^4N^7.
\tag{31}
\]

The fixed positive mass inverse and a bare-mass reflection were not
assumed in deriving these statements; (3) remains valid on the full
signed cap.

## 7. Exact relation to the five endpoint ratios and the remaining gap

The [physical faithfulness theorem][faithfulness] supplies `c_2>0`.
The original complete Gram gives `|c_1|<=c_2`. Direct differentiation
with the complete normalization term therefore gives

\[
\boxed{
\left|\partial_\beta\frac{c_1}{c_2}\right|
\le\frac{2^{47}N^7(b/\beta)^4}{c_2}.}
\tag{32}
\]

For either nonzero original endpoint mass, the positive factor
`sinh|log(1+m)|` is independent of beta. For each `i=1,2`, the other
four original ratios satisfy

\[
\boxed{\begin{aligned}
\left|\partial_\beta
\frac{\tau_i}{c_2\sinh|\log(1+m)|}\right|
&\le\frac{2^{46}N^7(b/\beta)^4}
 {c_2\sinh|\log(1+m)|}
 \left(1+\frac{|\tau_i|}{c_2}\right),\\
\left|\partial_\beta
\frac{s_i}{c_2\sinh|\log(1+m)|}\right|
&\le\frac{2^{46}N^7(b/\beta)^4}
 {c_2\sinh|\log(1+m)|}
 \left(1+\frac{|s_i|}{c_2}\right).
\end{aligned}}
\tag{33}
\]

The common physical partition cancels in these ratios before the
estimate. The derivative of their actual `c_2` denominator remains
in (32)–(33). The stronger connected determinant formula (29)–(30)
of [the input response theorem][response] likewise remains valid
with the improved bound (3).

The centering in section 4 removes a known scalar normalization of
the full Wilson kinetic word. It is not a proof that the interacting
odd-channel decay rate equals the reference decay rate, nor a bound
on an additive physical mass correction multiplied by N. Any truly
common amplitude factor cancels from the five ratios algebraically,
but their remaining interacting source-shape comparison must still
be established.

In particular (32)–(33) retain signal denominators, and none of these
bounds proves the five `1/32` errors required by [the existing
endpoint certificate][endpoint]. Neither physical endpoint signs
nor an admissible numerator crossing or sufficiently small mass
residuals follow. The improvement is the complete physical
Casimir-over-beta-squared mark and its new finite current, defect
and connected-response budgets. The actual B08.3 tuning supplier
and B08.4–B08.5 remain open.

## 8. Verification and provenance

The adjacent verifier checks the exact Bessel differential and
integral algebra, the Riccati subsolution and its initial sign,
the all-label coefficient recurrence, all rational constants and
moment exponents, the complete slab-count normalization cancellation,
the differentiated four-step Ward-defect identity, the current and
determinant budget arithmetic, and both endpoint substitutions.
Its finite algebra does not replace the analytic all-label proof or
the imported complete physical trace and source-placement theorem.

The source registry pins six byte-exact files to the declared input
tree. No physical integral has been replaced by a finite field
surrogate. Source-pin checks and distinct reviewer replays are
reported separately from the primary scientific check count.

[response]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1f014a7797c1b7c8b9208652b4343c710bf8ae8f/n1/research/cliff40_20261126/15/b08_running_domain/response/polynomial_full_current_response.md
[defect]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1f014a7797c1b7c8b9208652b4343c710bf8ae8f/n1/research/cliff40_20261126/15/b08_running_domain/response/sources/full_ward_defect_adjoint.md
[faithfulness]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1f014a7797c1b7c8b9208652b4343c710bf8ae8f/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/shape/inputs/full_physical_chi_faithfulness.md
[endpoint]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1f014a7797c1b7c8b9208652b4343c710bf8ae8f/n1/research/cliff40_20261126/15/b08_massive_endpoints_20261128/relative_current_endpoint_certificate.md
