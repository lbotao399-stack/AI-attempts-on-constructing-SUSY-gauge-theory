# The complete kinetic comparison after original signed normalization

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Input PR166: `c8445b5a2f305f4a6599b312748db00fc878ce47`.
Task `cliff40-15`, Issue149, original Wilson–Majorana B08/C14.

The root supplied the rare-event and finite-rank combination below.
`/root/normalization` checked the proposed mechanism and suggested the
sharper singular-value bound for correction Pfaffians; that contribution
is disclosed separately from its later analytic review. No new completion
credit is asserted. All original fields and all source coefficients remain.

## 1. Inputs and exact conventions

Use the original full `D_W(m)`, unitary skew charge matrix `C`,
`K=Re D_W(0)`, full source polynomial `P_m(U)`, compatible row matrix `F`,
output charge matrix `C_o`, and probe parameter `t` of the
[complete kinetic comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8445b5a2f305f4a6599b312748db00fc878ce47/n1/research/cliff40_20261126/15/b08_kinetic_source_control/signed_source/full_kinetic_comparison.md).
The original theta-zero gauge weight is `exp(-S_W/g^2)=exp(-beta S_W/4)`,
with `beta=4/g^2`. All `12N^4` spinor/color/site coordinates, compact links
and the antiperiodic temporal sign are retained.

In particular, the complete ordered exterior norm is

\[
 \|P_m(U)\|_t^2=\sum_I t^{|I|}|P_{m,I}(U)|^2,
 \qquad t\ge0.
 \tag{1}
\]

The original normalized vacuum is

\[
 Z_N(m,\beta,0)=\int e^{-\beta S_W/4}
 \frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}C}\,dU>0.
 \tag{2}
\]

The sign in (2) is retained. The positive quantity in the numerator below
is only a bound, not a replacement physical law.

The [original all-minor estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8445b5a2f305f4a6599b312748db00fc878ce47/n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/sources/compact_ward_root.md),
section4, uses the following existing parameters:

\[
 0<u\le\frac{g^2}{146279772979200},\qquad
 r=\frac1{1016064},\qquad
 \eta=N^4e^{-r/u^2},\qquad b=m+u.
 \tag{3}
\]

Assume

\[
\begin{gathered}
0<g\le1,\quad 3\mid N,\quad N\ge36,\quad
N>2\lceil u^{-1/2}\rceil+2,\quad \eta\le\tfrac14,\\
-\frac1{36864N^2}\le m\le0,\qquad b>0.
\end{gathered}
\tag{4}
\]

The signed cap `|m|<=1/2592` and the thermal condition `m>-1` follow
from (4). The same original event used by the input is

\[
 G=\{U:K(U)>uI\}.
 \tag{5}
\]

For each original coordinate Pfaffian minor with nonzero absolute
integral, the probability of `G^c` in its own absolute-minor gauge law is
at most `eta`. Identically zero minors contribute zero. The statement
holds for every removed coordinate set and includes the vacuum minor.
It is an input about each exact polynomial minor, not about the
nonpolynomial matrix absolute value or an altered density.

The cited input chooses the upper endpoint for `u`. The same proof
holds throughout the interval in(3): its exact conditional microbox
bound is `17[(146279772979200/4)u/g^2]^16<=17/4^16<=r/8`.
The cap condition holds because `g<=1`. The same localization at
`R=ceil(u^{-1/2})`, conditional rare-box iteration and union over all
`N^4` translated boxes give the stated `eta` for each exact absolute
minor law. No independence of microboxes is assumed. A complete
derivation is in [the threshold supplement](../normalization/tunable_kinetic_threshold.md),
authored by `/root/normalization`; its separate review is attributed
to `/root/scope_review`.

The [complete thermal heat theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8445b5a2f305f4a6599b312748db00fc878ce47/n1/research/cliff40_20261126/15/b08_kinetic_normalization/spectral/thermal_holonomy_heat_bound.md)
gives `lambda_9(K)>1/(36864N^2)`. Thus on (4),

\[
\begin{aligned}
&|K+m|-(K+m)\ge0,\\
&\big\||K+m|-(K+m)\big\|\le2|m|,\\
&\operatorname{rank}\bigl(|K+m|-(K+m)\bigr)\le8,\\
&|K+m|-(K+m)=0\quad\text{on }G.
\end{aligned}
\tag{6}
\]

These are identities and bounds on the complete original space; none
removes a coordinate. Rank limits an exact Pfaffian polynomial degree.

## 2. Original-normalized vacuum comparison

Under (3)--(4), the original physical normalization satisfies

\[
\boxed{\begin{aligned}
1\le{}&\frac1{Z_N(m,\beta,0)}\int e^{-\beta S_W/4}
\frac{\operatorname{Pf}\!\left(C[D_W(m)+|K+m|-(K+m)]\right)}
     {\operatorname{Pf}C}\,dU\\
\le{}&1+\frac{\eta}{1-2\eta}
\sum_{j=1}^{4}\binom{12N^4}{2j}
           \left(\frac{2|m|}{b}\right)^j.
\end{aligned}}
\tag{7}
\]

This proves a bound for the previously unbounded kinetic comparison
after division by the original signed partition. It holds despite
pointwise poles in its ratio to the original background Pfaffian.

### 2.1 All principal minors and the original good integral

For a coordinate subset `J` of size `2j`, the subscript `J^c` denotes
the complementary principal submatrix of the full antisymmetric
matrix. It is the exact coefficient associated with a saturated
coordinate source insertion. Its absolute integral on `G^c` obeys

\[
\begin{aligned}
&\int_{G^c}e^{-\beta S_W/4}
 |\operatorname{Pf}((CD_W(m))_{J^c})|\,dU\\
&\quad\le\frac{\eta}{1-\eta}
 \int_Ge^{-\beta S_W/4}
 |\operatorname{Pf}((CD_W(m))_{J^c})|\,dU.
\end{aligned}
\tag{8}
\]

On `G`, `Re D_W(m)>bI`; hence `||D_W(m)^{-1}||<=1/b`.
The oriented vacuum Pfaffian is positive there by the original
accretive continuation. The Pfaffian complementary-minor identity,
followed by the determinant bound for a principal submatrix of the
inverse, gives

\[
 |\operatorname{Pf}((CD_W(m))_{J^c})|
 \le b^{-j}|\operatorname{Pf}(CD_W(m))|\qquad(U\in G).
 \tag{9}
\]

Indeed, the absolute value of the complementary Pfaffian is the
absolute vacuum Pfaffian times
`|Pf(((CD_W(m))^{-1})_J)|`. Squaring the latter gives its determinant;
all `2j` singular values of that principal submatrix are at most `1/b`.
No inverse is taken on `G^c` or at a physical kernel.

The vacuum version of (8), its positive sign on `G`, and the ORIGINAL
signed integral (2) imply

\[
\begin{aligned}
 Z_N(m,\beta,0)
 &\ge\frac{1-2\eta}{1-\eta}
    \int_G e^{-\beta S_W/4}
      \frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}C}\,dU,\\
\frac1{Z_N(m,\beta,0)}
\int_G e^{-\beta S_W/4}
      \frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}C}\,dU
 &\le\frac{1-\eta}{1-2\eta}.
\end{aligned}
\tag{10}
\]

Combining (8)--(10) therefore yields, for EVERY original coordinate
minor,

\[
\frac1{Z_N(m,\beta,0)}
\int_{G^c}e^{-\beta S_W/4}
 |\operatorname{Pf}((CD_W(m))_{J^c})|\,dU
 \le\frac{\eta}{1-2\eta}b^{-j}.
\tag{11}
\]

The unitary charge orientation has modulus one and introduces no
factor in (9)--(11).

### 2.2 The expansion terminates exactly

For two antisymmetric matrices `A,B` of the same even size, the exact
exterior expansion is the sum, over all even coordinate subsets `J`,
of `Pf(B_J) Pf(A_{J^c})`, with the sign of the permutation that places
the ordered coordinates of `J` before those of `J^c`. This follows
by multiplying the complete exponential Grassmann polynomials.
Apply this identity to the full matrices

\[
 CD_W(m),\qquad C\bigl(|K+m|-(K+m)\bigr).
 \tag{12}
\]

The second is antisymmetric by the original charge compatibility.
Equation(6) makes its principal Pfaffians vanish identically at
degrees `j>4`. For `|J|=2j`, singular-value control gives

\[
 \left|\operatorname{Pf}\!\left(
 [C(|K+m|-(K+m))]_J\right)\right|\le(2|m|)^j.
 \tag{13}
\]

There is no extra pairing factorial: the square is one determinant
of size `2j`, bounded by the `2j`th power of the full operator norm.
On `G` the whole correction is zero. Subtract the exact `j=0`
vacuum term before integrating, retain all subsets, and use (11).
There are exactly `binom(12N^4,2j)` subsets. This gives the upper
bound (7). The pointwise complete kinetic comparison bounds the
absolute original Pfaffian, whose integrated absolute value bounds
the original signed partition. That proves the lower bound in (7).

## 3. Every coefficient of each complete finite source family

Keep all source rows and all source subsets in (1), with the original
charge and chirality compatibility. Let `dim C_o` be the full number
of output coordinates of the existing square output charge matrix;
it is even. The row matrix may depend on every original compact link.
Only its finite uniform operator norm `sup_U ||F(U)||` enters below.

The following bound retains every source degree:

\[
\boxed{\begin{aligned}
&\frac1{Z_N(m,\beta,0)}\int e^{-\beta S_W/4}\|P_m(U)\|_t\,dU\\
&\le1+\frac{1-\eta}{1-2\eta}
 \left[\left(1+\frac{t\sup_U\|F(U)\|^2}{b}\right)^{\dim C_o/2}-1\right]\\
&\quad+\frac{\eta}{1-2\eta}
 \sum_{j=1}^{\min(6N^4,\,4+\dim C_o/2)}\binom{12N^4}{2j}
 \left(\frac{2|m|+t\sup_U\|F(U)\|^2}{b}\right)^j.
\end{aligned}}
\tag{14}
\]

For `t>0`, every original coefficient satisfies

\[
 \frac{\left|\int e^{-\beta S_W/4}P_{m,I}(U)\,dU\right|}
 {Z_N(m,\beta,0)}
 \le t^{-|I|/2}\times\text{the explicit right side of (14)}.
 \tag{15}
\]

Bounded gauge spectators multiply (14)--(15) by their actual supremum.
Unequal positive exterior radii are bounded by their maximum radius in the
original complete compatible family. Row weighting may also be used when
it preserves both original compatibility relations; arbitrary diagonal
row weights need not preserve them. A source derivative
is an exact coefficient insertion, not a deletion of the other sources.

To prove (14), use the previously proved pointwise majorant

\[
\|P_m(U)\|_t\le
\frac{\operatorname{Pf}\!\left(C[D_W(m)+|K+m|-(K+m)+tF^\dagger F]\right)}
 {\operatorname{Pf}C}.
\tag{16}
\]

On `G`, the kinetic correction vanishes and the entire source probe obeys

\[
1\le\frac{\operatorname{Pf}(C[D_W(m)+tF^\dagger F])}
             {\operatorname{Pf}(CD_W(m))}
\le\left(1+\frac{t\sup_U\|F(U)\|^2}{b}\right)^{\dim C_o/2}.
\tag{17}
\]

For the upper bound, square the ratio and use the full determinant
identity `det(I+tD_W(m)^{-1}F^dagger F)`. Its rank correction is at
most `dim C_o`, with norm at most `t sup||F||^2/b`; the product of
all nontrivial eigenvalue factors is bounded by the corresponding
power. The lower bound is the original monotonicity under a
nonnegative compatible Hermitian perturbation. It is used only on `G`.

On `G^c`, expand the complete sum of kinetic and source corrections
against ORIGINAL coordinate minors as in (12). Its norm is at most
`2|m|+t sup||F||^2`, its rank is at most `8+dim C_o`, and its expansion
terminates at `j<=min(6N^4,4+dim C_o/2)`. Subtract the original vacuum
term first; it integrates to (2), not to an auxiliary partition.
Equation(17) controls the remaining good part via (10), and (11)
controls every bad part. This proves (14), with no exchange of an
infinite source sum or a mass limit through a singular integrand.

## 4. The simultaneous logarithmic coupling and explicit error

Take the original running coupling `g_N^2=K_0/log N`, for ANY fixed
`K_0>0`, set `u=g_N^2/146279772979200` in this section, and take all
sufficiently large required periods. Assume the
finite conditions (4) and `|m|<=u/2`; the latter holds uniformly on
the full interval (4) for all sufficiently large `N`.
Using `b>=u/2` and `binom(12N^4,2j)<=(12N^4)^{2j}/(2j)!`, (7) gives

\[
\begin{aligned}
&0\le\frac1{Z_N}\int e^{-\beta S_W/4}
 \frac{\operatorname{Pf}(C[D_W(m)+|K+m|-(K+m)])}
      {\operatorname{Pf}C}\,dU-1\\
&\le2N^4
 \exp\!\left[-\frac{146279772979200^2}{1016064K_0^2}(\log N)^2\right]
 \sum_{j=1}^{4}\frac1{(2j)!}
 \left(\frac{146279772979200\,N^6\log N}{64K_0}\right)^j.
\end{aligned}
\tag{18}
\]

For every fixed real `p>=0`, multiplication of the right side of
(18) by `N^p` gives a quantity tending to zero. This follows directly
by taking logarithms of each of its FOUR terms: the negative
quadratic polynomial in `log N` dominates the linear term and
`j log log N`. Thus the original-normalized kinetic cost tends to one,
uniformly on the entire displayed negative interval, faster than
every fixed inverse power of `N`.

For each fixed finite complete output family, if
`t sup_U||F(U)||^2/b` is bounded, (14) is uniformly bounded on the same
interval. Its last line tends to zero faster than every inverse power.
More generally this conclusion for the last line holds whenever that
source ratio grows no faster than a fixed power of `N`; the first line
then retains its stated explicit polynomial source price. If that ratio
tends to zero, the entire original-normalized norm in (14) tends to one.
This includes complete kernel saturation and all original source degrees.
No uniform bound is asserted for an output dimension growing with `N`.

The new interval has endpoint of order `N^{-2}` with the EXACT constant
in (4). Its width exceeds the earlier `1/(12N^4)` interval exactly
when `N^2>3072`; among periods divisible by three, the first is57.
Unlike the previous degree-only theorem, (7) and (18) actually divide
by the physical signed partition and control that ratio.

## 5. The same integer theta term remains in the action

Use the original integer charge `Q(U)`, with `|Q(U)|<=4N^4`, of the
[existing theta family](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8445b5a2f305f4a6599b312748db00fc878ce47/n1/research/cliff40_20261126/15/b08_theta_family/theta/integer_theta_extension.md).
This section keeps its exact phase `exp(i theta Q)`. The vacuum
absolute-to-signed ratio from the same event is at most `1/(1-2eta)`.
Consequently, for complex `theta`,

\[
 \frac{|Z_N(m,\beta,\theta)|}{Z_N(m,\beta,0)}
 \ge1-\frac{e^{4N^4|\theta|}-1}{1-2\eta}.
\tag{19}
\]

Whenever `e^{4N^4|theta|}<2-2eta`, the denominator is nonzero.
For the full source numerator the absolute phase costs at most
`exp(4N^4|Im theta|)`. Thus (14), divided by the positive right side
of (19) and multiplied by this phase factor, bounds the full source
norm with the ORIGINAL theta-dependent signed normalization.
Every theta derivative of an unnormalized coefficient has the further
exact bound `(4N^4)^k` at derivative order `k`, before the same phase
factor. This is an explicit finite complex-theta disk; it is not a
fixed nonzero-theta continuum theorem. No derivative of the discontinuous
charge in gauge space is taken, and the existing Ward-interface term
is not discarded.

## 6. What this proves and what remains open

The new ingredient is a finite-rank expansion on the uncontrolled set
with a separate original-minor law for EVERY term. The small correction
trace was insufficient pointwise; here it is not used as a relative
logarithmic determinant bound. The argument works even when the original
background Pfaffian vanishes and the comparison stays positive.

The accepted physical mass prescription, its determinant, and the actual
tuning requirement are unchanged. Neither (7) nor (14) puts the tuned
masses inside (4). On the logarithmic coupling family, the inherited
necessary visibility estimate already excludes a polynomially visible
critical family in this interval. We therefore do not claim original
B08.2.2.2, B08.3, B08.4, B08.5 or C14 complete. No critical Ward residual,
compatible interacting trajectory, fixed-coarse-field supremum, complete
renormalized current bound or continuum construction follows here.

The finite verifier checks the full Pfaffian expansion, its rank stop,
complementary minors, exact signed normalization algebra, all output
subsets in its finite source fixture, and the constants in (18).
Only the written argument using the pinned analytic inputs proves
arbitrary-period estimates. No formal proof-kernel check is claimed.
