# Direct complete-source bounds on a negative interval of size g squared

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/normalization`.
Input `c8445b5a2f305f4a6599b312748db00fc878ce47`, PR 166,
Issue 149, task `cliff40-15`; original Wilson–Majorana B08/C14.

The direct finite-output source strategy was proposed by
`/root/scope_review`. The coefficient proof and the complete norm
argument below were developed by `/root/normalization`, using the
original-minor normalization estimate proved by `/root`.
Independent analytic review of this note is assigned to `/root`,
who did not author the direct source argument. The exact polynomial
identity is checked in the separately authored averaging verifier by
`/root/physical_current`. These are internal AI roles.

## 1. Full physical source theorem

Keep the complete original `P_m(U)`, source rows `F(U)`, output charge
matrix `C_o`, mass `m`, coupling `g`, `K`, `Z_N`, probe radius `t`
and ordered source subsets of the
[input source conventions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8445b5a2f305f4a6599b312748db00fc878ce47/n1/research/cliff40_20261126/15/b08_kinetic_source_control/signed_source/full_kinetic_comparison.md).
The original exterior norm includes every subset:

\[
\|P_m(U)\|_t^2=\sum_I t^{|I|}|P_{m,I}(U)|^2.
\tag{1}
\]

Use the existing threshold notation, with its original equality
choice sufficient for every result in this note:

\[
\begin{gathered}
0<g\le1,\quad
u=\frac{g^2}{146279772979200},\quad
r=\frac1{1016064},\quad \eta=N^4e^{-r/u^2},\quad b=m+u,\\
3\mid N,\quad N\ge36,\quad
N>2\lceil u^{-1/2}\rceil+2,\quad \eta\le\frac14,\quad
-u<m\le0.
\end{gathered}
\tag{2}
\]

These hypotheses imply the inherited mass cap `|m|<=1/2592` and
`b>0`. The original signed thermal partition is positive. The
full rows may depend on all compact links; their finite uniform
operator norm appears explicitly. For every original even subset
`I`, put `k=|I|/2` only to display its degree. Then

\[
\boxed{
\frac{\displaystyle\int e^{-\beta S_W/4}|P_{m,I}(U)|\,dU}
     {Z_N(m,\beta,0)}
\le
\left(\frac{\sup_U\|F(U)\|^2}{b}\right)^k
\frac{(1-\eta)+\eta\binom{12N^4}{2k}}{1-2\eta}.}
\tag{3}
\]

Every odd coefficient is zero by the original Gaussian fermion parity.
This is an exact zero, not an omission of odd source tags. A binomial
coefficient with lower argument exceeding its nonnegative upper
argument is zero; such high-degree coefficients vanish as well.

For the complete compatible source row family, the stronger whole-norm
bound is

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\int e^{-\beta S_W/4}\|P_m(U)\|_t\,dU}
 {Z_N(m,\beta,0)}\\
&\le\frac{1-\eta}{1-2\eta}
 \left(1+\frac{t\sup_U\|F(U)\|^2}{b}\right)^{\dim C_o/2}\\
&\quad+\frac{\eta}{1-2\eta}
 \sum_{k=0}^{\dim C_o/2}
 \binom{\dim C_o}{2k}\binom{12N^4}{2k}
 \left(\frac{t\sup_U\|F(U)\|^2}{b}\right)^k.
\end{aligned}}
\tag{4}
\]

The bound is on the original source functional divided by the original
signed partition. It does not estimate the nonpolynomial kinetic
comparison at these larger negative masses, and does not need that
comparison to have small rank. All source degrees remain in (4).

## 2. Exact coefficient identity through every kernel

Order the `12N^4` physical coordinates as in the original Berezin
orientation. For each ordered coordinate subset
`J={j_1<...<j_(2k)}`, its complement retains the inherited order.
The sign of the permutation placing `J` before its complement is
`(-1)^(sum_a(j_a-a))`, using coordinate labels beginning with one.
The complete polynomial identity is

\[
\boxed{\begin{aligned}
P_{m,I}(U)
=\frac1{\operatorname{Pf}C}
\sum_{\substack{J\subset\{1,\ldots,12N^4\}\\ |J|=2k}}
(-1)^{\sum_{a=1}^{2k}(j_a-a)}
\det F_{I,J}(U)\,
\operatorname{Pf}\!\left((CD_W(m))_{J^c}\right).
\end{aligned}}
\tag{5}
\]

It follows by expanding the entire source exponential and the
entire original Gaussian exponential. Reordering the `2k` selected
source couplings gives `(-1)^k`. Their complementary Gaussian term
gives `(-1)^(6N^4-k)`. The product is `(-1)^(6N^4)=1`, leaving
exactly the coordinate permutation in (5). Antisymmetrizing all
source row choices gives the displayed determinant. There is no
inverse or division by a background Pfaffian in (5), so every
kernel-saturating coefficient is retained.

On an invertible background the same identity is

\[
P_{m,I}(U)=(-1)^k w_m(U)
\operatorname{Pf}\!\left(
F_I(U)(CD_W(m))^{-1}F_I(U)^T\right),
\qquad w_m(U)=\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}C}.
\tag{6}
\]

The sign in (6) is consistent with (5) by the complementary-minor
formula. Only its absolute value is used in the estimates below.

## 3. Integrate the original coefficients on the same good and bad sets

The good event is the original `G={K>uI}`. The inherited all-minor
estimate and the signed normalization argument in
[the integrated theorem](../averaging/integrated_kinetic_comparison.md)
give

\[
\begin{aligned}
&\frac1{Z_N}\int_G e^{-\beta S_W/4}w_m(U)\,dU
\le\frac{1-\eta}{1-2\eta},\\
&\frac1{Z_N}\int_{G^c}e^{-\beta S_W/4}
\left|\operatorname{Pf}((CD_W(m))_{J^c})\right|\,dU
\le\frac{\eta}{1-2\eta}b^{-k}\quad(|J|=2k).
\end{aligned}
\tag{7}
\]

Here and below `Z_N` in a formula is the same
`Z_N(m,beta,0)`. The unitary original charge matrix has Pfaffian
of modulus one. The second bound in (7) is applied to each exact
original coordinate minor, without a field-dependent source weight
inside that minor's probability law.

On `G`, the original inverse has norm at most `1/b` and its vacuum
orientation is positive. Equation (6) and the determinant bound
for its size-`2k` covariance matrix give

\[
|P_{m,I}(U)|
\le w_m(U)\left(\frac{\sup_U\|F(U)\|^2}{b}\right)^k.
\tag{8}
\]

The transpose has the same singular-value norm as the original row
matrix; no reality or commutation assumption on the rows is needed
for (8). Its good integral supplies the first term in (3).

On `G^c`, use (5). Every `2k`-entry source submatrix has determinant
bounded by `sup_U||F(U)||^(2k)`, because each of its singular values
is bounded by the full row norm. Sum over the exactly
`binom(12N^4,2k)` coordinate subsets, use the second bound in (7)
for each, and keep the same original denominator. This gives the
second term in (3). All gauge dependence of the original source
rows is retained before taking their stated deterministic norm bound.

For (4), on `G` the original complete compatible-source comparison
and its determinant-rank estimate give

\[
\|P_m(U)\|_t
\le w_m(U)
\left(1+\frac{t\sup_U\|F(U)\|^2}{b}\right)^{\dim C_o/2}.
\tag{9}
\]

On `G^c` the triangle inequality for the **entire** exterior norm is

\[
\|P_m(U)\|_t
\le\sum_{k=0}^{\dim C_o/2}
\sum_{|I|=2k}t^k|P_{m,I}(U)|.
\tag{10}
\]

Use the already established bad part of (3) on all
`binom(dim C_o,2k)` source subsets. Combining it with (9) and the
first line of (7) proves (4). There is no passage through a
background inverse on the bad set and no source-degree limit is
discarded. In particular at `t=0`, (4) is the original average-sign
bound `Z_abs/Z_N<=1/(1-2eta)`.

## 4. An explicit negative interval on the simultaneous coupling

On the original family `g_N^2=K_0/log N`, every fixed `K_0>0` admits
all sufficiently large required periods in (2). On the whole interval

\[
\boxed{
-\frac{g_N^2}{292559545958400}\le m\le0,}
\tag{11}
\]

one has

\[
\begin{aligned}
b&\ge\frac{K_0}{292559545958400\log N},\\
\eta&=N^4\exp\!\left[
-\frac{146279772979200^2}{1016064K_0^2}(\log N)^2\right].
\end{aligned}
\tag{12}
\]

For each fixed finite complete output family, the finite sum in (4)
contains at most `dim C_o/2+1` terms. If the displayed source ratio
`t sup||F||^2/b` is bounded by a fixed power of `N`, every bad term
in (4) tends to zero faster than any fixed inverse power of `N`.
This follows from (12) and
`binom(12N^4,2k)<=(12N^4)^(2k)/(2k)!` at every fixed degree.
The good term retains its exact source-radius power and is bounded
when that source ratio is bounded. No growing output dimension is
silently substituted in this fixed-family limit.

The mass interval (11) is much wider than either a constant multiple
of `N^(-2)` or the adaptive interval from the kinetic-comparison
theorem. The object bounded here is the original complete physical
source norm. No assertion about the larger kinetic-majorant cost
on (11) is needed or made.

## 5. The unchanged physical hierarchical source normalization

The [original hierarchical-source proof, sections 4 and 6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8445b5a2f305f4a6599b312748db00fc878ce47/n1/research/stage35_followup_20261124/sources/conditional_density_and_full_sources.md)
already defines `A_F=ell sum_j R_j^(-4)` for its fixed physical
period and source cubes, with any declared source-completion factor
retained. Its exact row budget gives

\[
\sup_U\|F(U)\|^2\le\frac{A_F}{N}.
\tag{13}
\]

All hierarchical paths, original four-spinor outputs and color
transports remain in this budget. It is not a replacement by a
slice-local row. Combining (3), (11)--(13) gives, for every positive
even source degree `2k`,

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\int e^{-\beta S_W/4}|P_{m,I}(U)|\,dU}
 {Z_N(m,\beta,0)}\\
&\le
\left(\frac{292559545958400A_F}{K_0}
\frac{\log N}{N}\right)^k
\frac{\displaystyle 1-\eta+
\frac{12^{2k}}{(2k)!}N^{8k+4}
\exp\!\left[-\frac{146279772979200^2}
 {1016064K_0^2}(\log N)^2\right]}{1-2\eta}.
\end{aligned}}
\tag{14}
\]

Thus every positive fermionic coefficient in this SAME declared
bounded-row source algebra tends to zero uniformly on (11). The
complete exterior norm tends to one at each fixed finite radius.
Its lower bound one follows from the empty coefficient and
`Z_abs>=Z_N`; the upper bound follows from (4), (12) and (13).

This extends the previously nonnegative-mass bounded-row theorem to
a proved negative interval while improving its explicit coefficient
price. It does not identify the spectrum of the entire fermion
sector. Fine-curvature rows or other composites with additional
inverse-spacing renormalization must retain their own row norm;
they do not automatically satisfy (13).

## 6. Spectators, theta and acceptance

A bounded gauge spectator multiplies (3)--(4) by its actual uniform
bound. These are complete gauge-L1 estimates; disintegration cannot
increase their integrated absolute norm, but no pointwise supremum
over normalized conditional coarse fields is asserted. Arbitrary
positive finite source radii can be dominated by a common maximum
radius in the original compatible family. Individual row weighting
requires the original charge and chirality relations to remain true.

The integer-theta family is also retained. Apply exactly the original
partition lower bound (19) and the absolute phase factor in section 5
of the integrated theorem to (3)--(4). This gives the same explicit
nonzero complex-theta disk with the original theta-dependent signed
normalization. No discontinuous-charge Ward term is dropped and no
fixed nonzero-theta continuum limit is inferred.

The original critical-domain gate is still open. The inherited
necessary visibility estimate places a polynomially visible critical
channel at masses no greater than
`-g_N^2/146279772979200` plus its displayed `log N/N` remainder.
Interval (11) ends at half that negative magnitude and cannot contain
such a family for all sufficiently large periods. Equations (3)--(14)
therefore prove a substantive original-normalization and source-domain
advance, but they do not prove actual tuned-mass inclusion, the
required Ward residual, compatible interacting evolution or full C14
renormalized-source acceptance. No score increase is requested here.
