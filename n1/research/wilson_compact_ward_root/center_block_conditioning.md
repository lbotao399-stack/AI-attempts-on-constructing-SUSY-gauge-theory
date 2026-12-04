# Exact center-block integration of the complete Wilson Ward rows

Task `B08-wilson`, [Issue 15][issue], existing PR298. Human operator:
Li Botao. Author: OpenAI ChatGPT GPT-6 Astra Pro, `/root/ward_research`.
Date: 5 December 2026 (Asia/Shanghai). Instruction and assessment input:
`496b64b7c802cf87e13431a8b22630ea45a352a2`. Scientific input:
PR298 `700f96551bdab198120074e2c5b9bb5bc847adf2`.

This is an exact variance reduction for the original sign search, not a
negative-numerator theorem. It integrates an extensive set of center signs
without enumerating its exponentially many lifts. The complete Majorana
cofactor, four-leaf curvatures, both spin projections, every origin and the
three clocks `t-1,t,t+1` remain. The resulting six-row mean and the physical
signed normalization are unchanged.

The notation `N,t,beta,E,dmu,f,J` is that of [the original sampling note][sampling].
Here `f` is the six-dimensional real vector of undivided original rows at a
fixed mass. The symbol `B_e` denotes the **six-plaquette** half-trace sum
at the selected link `e`, as in [the fixed-coupling link identity][sign];
it is not the five-staple sum used in [the local plaquette-star formula][local].
Coefficient subscripts on `f` below mean the coefficients of its explicitly
displayed center-sign polynomial. These coefficients are obtained from the
same original rows, not from a new physical normalization.

## 1. Twelve blocks covering all links, including odd periods

Take the prescribed periodic torus `3|N`, `N>=36`. For each direction
`mu=0,1,2,3` and residue `c=0,1,2`, select its forward links whose tails obey

\[
\sum_{\nu\ne\mu}x_\nu=c\pmod 3.                                      \tag{1}
\]

Each block has exactly `N^4/3` links. It is periodic because `3|N`.
A plaquette containing direction `mu` has two such parallel links, whose
transverse sums differ by one modulo three. Thus **every plaquette meets
at most one selected link**. The twelve blocks partition all forward links.
This construction needs no even-period assumption or fundamental lift with
positive plaquette half-traces.

Condition on all other links and on each selected link modulo its center.
Choose any representatives and write their center signs as `epsilon_e=+/-1`.
Let `B_e` be the sum of the six incident fundamental half-traces evaluated
at those representatives. The no-shared-plaquette property gives the exact
conditional weight and means

\[
\begin{aligned}
\Pr(\{\epsilon_e\}\mid\text{exterior and selected adjoint links})
 &=\prod_e\frac{\exp(\beta B_e\epsilon_e)}{2\cosh(\beta B_e)},\\
\mathbb E(\epsilon_e\mid\text{same data})&=\tanh(\beta B_e),
\qquad |B_e|\le6 .                                                 \tag{2}
\end{aligned}
\]

The conditioning in (2) uses the positive pure Wilson probability
`dmu/int dmu`. It does not replace the signed Majorana functional by an
absolute Pfaffian. Any center-invariant positive proposal factor can also
be included without changing (2). A general center-dependent importance
proposal requires its own conditional weights; the conclusion is not
silently transferred to that proposal.

The adjoint transport is unchanged under `U_e -> -U_e`, so the full
`D_W(m)`, its antiperiodic seam, oriented Pfaffian and **every** complementary
Pfaffian minor are identical on the orbit. This includes physical kernels
and every mass derivative. Only the two fundamental clover factors in
each row term depend on these center signs.

## 2. Complete rows from conditional clovers

Use the four based words and coefficient `1/8` in [the original clover,
equation (4)][clover]. For a leaf meeting a selected link `e`, replace

\[
\frac18(U_p-U_p^{-1})\quad\hbox{by}\quad
\tanh(\beta B_e)\frac18(U_p-U_p^{-1}).                              \tag{3}
\]

Leave a leaf meeting no selected link unchanged. Sum all four leaves and
all six curvature planes. Insert these conditional clovers into the
original source and sink rows with the **same** Majorana cofactor.

For a fixed source origin the source layers are `o-1,o,o+1`; the union
of shifted sink layers is `o+t-2,...,o+t+2`, with `t=N/3`. Their least
cyclic separation is `t-3>=9`, so no selected link occurs in both a source
leaf and a sink leaf in any term. Each leaf contains at most one selected
link. Independence in (2) therefore makes the product of its two
conditional clovers exactly the conditional expectation of that term.
Linearity restores every original spatial sum, centered difference,
Clifford contraction and spin projection. The identity holds simultaneously
for all source origins and for every bare mass. This is averaging of the
complete original insertions; it is not a new regulator or omission of
contact terms. For overlapping source supports the product rule (3) would
need the repeated-sign correction and is not asserted here.

The staple and clover pass costs `O(N^4)` arithmetic and stores at most
`O(N^4)` real factors. It does not require enumeration of the
`2^(N^4/3)` lifts. The Wilson matrix is unchanged, so an existing matrix
factorization or all relevant source columns can be reused. A code that
only computed selected inverse contractions may need additional source
right-hand sides; no reduction in the cost of obtaining the original
full cofactor is claimed. At a singular Wilson matrix use the original
minor representation, which is equally invariant.

In the November source language, `Calibration.Transported` starts from
the actual density multiplied by its physical mark; see the pinned
definition [lines 166--171][qcd]. Equations (2)--(3) integrate a finite
subgroup of those actual Wilson variables. Their proof uses Haar
invariance and the full original mark, without importing the donor's
unproved massless or RG hypotheses.

## 3. An exact covariance budget at the actual coupling

At each fixed conditioned field the complete six-row vector has the
finite expansion

\[
f(\epsilon)=f_0+\sum_e f_e\epsilon_e+
                     \sum_{e<e'}f_{ee'}\epsilon_e\epsilon_{e'} .       \tag{4}
\]

This degree bound follows from the two separated clovers, not from an
approximation of the cofactor. Define the coefficients of the centered
linear terms explicitly by

\[
\widetilde f_e=f_e+\sum_{e'\ne e}
                  \tanh(\beta B_{e'})f_{ee'},                         \tag{5}
\]

where `f_ee'=f_e'e` in this one formula. The centered expansion is

\[
\begin{aligned}
f-\mathbb E(f\mid\text{conditioning})
={}&\sum_e\widetilde f_e[\epsilon_e-\tanh(\beta B_e)]\\
 &+\sum_{e<e'} f_{ee'}
 [\epsilon_e-\tanh(\beta B_e)]
 [\epsilon_{e'}-\tanh(\beta B_{e'})].                                 \tag{6}
\end{aligned}
\]

Distinct centered monomials are orthogonal under (2). Consequently the
**full matrix** of conditional covariances is exactly

\[
\begin{aligned}
\operatorname{Cov}(f\mid\text{conditioning})
={}&\sum_e\operatorname{sech}^2(\beta B_e)
                       \widetilde f_e\widetilde f_e^{\mathsf T}\\
 &+\sum_{e<e'}\operatorname{sech}^2(\beta B_e)
                  \operatorname{sech}^2(\beta B_{e'})
                       f_{ee'}f_{ee'}^{\mathsf T}.                    \tag{7}
\end{aligned}
\]

No electric/magnetic or spin cross covariance is discarded. In particular
this is the exact variance removed by replacing `f` with (3).
At the prescribed coupling,

\[
\operatorname{sech}^2(\beta B_e)
\ge\operatorname{sech}^2(24\log N)
=\frac{4N^{48}}{(N^{48}+1)^2}\ge N^{-48}.                            \tag{8}
\]

Let `d` be the number of selected links occurring in (4), so
`d<=N^4/3`. For any real row-coordinate vector, apply Cauchy--Schwarz to
the `d-1` terms in (5), using `|tanh|<=1`, then sum over `e`. It gives
the following quadratic-form inequality:

\[
\sum_e f_ef_e^{\mathsf T}+\sum_{e<e'}f_{ee'}f_{ee'}^{\mathsf T}
\preceq
2\sum_e\widetilde f_e\widetilde f_e^{\mathsf T}
 +(4d+1)\sum_{e<e'}f_{ee'}f_{ee'}^{\mathsf T}.                         \tag{9}
\]

For `d>=1`, (7)--(9) therefore imply

\[
\boxed{\operatorname{Cov}(f\mid\text{conditioning})\succeq
 \frac{N^{-96}}{4N^4/3+1}
 \left[\sum_e f_ef_e^{\mathsf T}
             +\sum_{e<e'}f_{ee'}f_{ee'}^{\mathsf T}\right].}           \tag{10}
\]

For `d=0` both sides vanish. The bracket is the covariance on the same
block with **uniform** center signs and the same conditioned field.
Thus the controlled local center noise is not assigned an exponential
in four-volume loss. This lower bound measures the noise actually removed;
it gives no lower bound on the signed mean or on the remaining variance.
Using (7), rather than the conservative (10), retains the exact gain.

## 4. No determinant contrast gains variance on two independent histories

Write `bar f` for (3), and use expectations under the original normalized
pure Wilson probability. Set
`Q=E(ff^T)`, `bar Q=E(bar f bar f^T)`, and
`D=E Cov(f|conditioning)`. These letters denote finite moment matrices,
not a modified Wilson Dirac operator. Conditional expectation gives

\[
Q=\bar Q+D,\qquad D\succeq0,\qquad\mathbb E\bar f=\mathbb Ef.        \tag{11}
\]

For the symmetric coefficient matrix `J` of any original numerator,
denominator or contrast in [the sampling note][sampling], the two histories
remain independent. Their signed integral is unchanged. Their second
moments, and hence their variances, differ by exactly

\[
\begin{aligned}
&\mathbb E\!\left[(f(U)^{\mathsf T}Jf(U'))^2\right]
 -\mathbb E\!\left[(\bar f(U)^{\mathsf T}J\bar f(U'))^2\right]\\
&\quad=2\operatorname{tr}(JDJ\bar Q)
                 +\operatorname{tr}(JDJD)\ge0.                       \tag{12}
\end{aligned}
\]

Each trace is nonnegative: the first is the squared Frobenius norm of
`D^(1/2) J bar Q^(1/2)`, and the second that of `D^(1/2) J D^(1/2)`.
No positive-semidefinite assumption on `J` is used. For a nonsymmetric
kernel the complete difference is
`tr(J D J^T bar Q)+tr(J bar Q J^T D)+tr(J D J^T D)`, again nonnegative.
Multiplying by the pure partition factors to return to raw integrals,
or dividing by the same physical `Z_m^2`, preserves the comparison.

One may choose any of the twelve blocks independently of the measured
field, or select a fixed block for production. Randomizing uniformly over
the twelve preserves every mean and averages their variance reductions.
This assertion concerns one exact conditional average. It is not a claim
that twelve sequential replacements by (3) integrate all center signs:
after a first replacement, the nonlocal hyperbolic factors change the
form of the next conditioned observable.

## 5. Combine the block with the existing all-origin Haar cancellation

Use the four-mask group at even period or the sixteen-mask group at odd
period from [the all-origin construction][all], with its original masks
`g`, rows `R_g` and full action deficits `E_g`. Combine that group with
all sign flips of a block (1). The two groups commute. Their intersection
causes a constant multiplicity in the double sum, which cancels between
the conditional numerator and denominator.

On each of those four or sixteen lifted backgrounds, compute its six-
staple sums `B_e^(g)` and its block-averaged full row by (3), denoted
`bar R_g`. The exact conditional reading on the generated group is

\[
\boxed{
\frac{\displaystyle\sum_g
 e^{-\beta(E_g+\sum_e B_e^{(g)})}
 \left[\prod_e2\cosh(\beta B_e^{(g)})\right]\bar R_g}
 {\displaystyle\sum_g
 e^{-\beta(E_g+\sum_e B_e^{(g)})}
 \left[\prod_e2\cosh(\beta B_e^{(g)})\right]} .}                    \tag{13}
\]

Indeed the action at fixed `g` and block signs is
`E_g+sum_e B_e^(g)(1-epsilon_e)`. Summing its exponential first over
the independent signs gives exactly (13), including the term
`exp(-beta sum_e B_e^(g))`. All weights are positive. At Haar stiffness
they are equal, and the numerator is zero for every complete original
row at every origin: at each fixed block-sign assignment the sum over
the original four or sixteen masks is zero. Thus the original exact
Haar-null control survives this extensive conditional integration.

This formula costs four or sixteen block passes, rather than an
enumeration of up to `16*2^(N^4/3)` lifts. It uses the same full Wilson
matrix throughout. Its conditional sigma-algebra is contained in both
the block-only and the original-mask-only sigma-algebras. Conditional
Jensen therefore shows that the six-row covariance and the independent-
history second moments cannot exceed those after **either** individual
conditioning. This is one exact generated-group average, not an
unjustified composition of the two conditional-mean formulas.

More explicitly, its conditional covariance is the weighted average,
with the positive normalized weights in (13), of the block covariances
(7), plus the covariance of the block means `bar f_g` under those
weights. The latter is positive semidefinite. The local lower gain (10)
therefore survives after averaging the corresponding uniform-block
coefficient covariances over `g`. The remaining signed mean is unchanged.

## 6. Relation to earlier center results and remaining gate

The [local-star proof][local] integrates eight marked edges and controls
center defects on compatible orbits. The [all-origin construction][all]
uses four or sixteen specially chosen global masks and proves exact Haar
cancellation. The [slab result][slabs] bounds a removed contribution in
physical signed-vacuum units. All remain valid at their stated scope.
Here (1)--(3) sum an extensive **independent conditional block**, and
(7)--(12) quantify its complete six-row and two-history variance gain.
This needs no restriction to positive representatives and no empirical
calibration matrix. It does not assert universal Haar cancellation of
the complete row after one block.

The complete sign of the remaining interacting mean is still unknown.
Independent equilibrium draws, cofactor evaluation, signed confidence
margins and coverage of every required cutoff remain necessary. In
particular no empirical orbit or exact algebraic check below proves
`P_N<0`. B08.3.3 and the reviewed score `1012/25=40.48` are unchanged.

The adjacent replay checks periodic block geometry, actual full Wilson
matrix center invariance and exact complete four-leaf curvature tensors.
At `N=36,39,42` its binary-tetrahedral fundamental links have half-integral
plaquette half-traces, making all factors `N^(4 B_e epsilon_e)` rational:
these finite conditional checks use the **actual** `beta=4 log N`, not a
floating-point approximation to it. It also checks (7), (9), (10), and
(12) with exact rational arithmetic. These tests do not evaluate an
unrestricted Haar integral or constitute Lean verification.

Reproduce from this directory:

```sh
python3 -I -B verify_center_block_conditioning.py --output center_block_conditioning_receipt.json
```

The author execution passed 197,402 individual assertions, of which
165,888 are residue/seam geometry comparisons. The substantive finite
matrix/source checks include 23,814 full Wilson spin-basis coefficients,
2,916 direct conditional clover-tensor components, another 2,916 components
for the generated-group normalization, 108 covariance entries and twelve
independent-history contrast identities. The six scalar components used
for the last covariance diagnostics are explicitly selected components of
the complete curvature tensor; they are not misidentified as numerical
values of the six physical Ward readings. The tensor identity applies to
those physical contractions by linearity and the separately checked full
cofactor invariance.

The [execution receipt](center_block_conditioning_receipt.json) pins the
verifier SHA256. The [source manifest](center_block_sources.json) records
seven immutable input Git blobs, byte counts and SHA256 hashes. Their
local audit copies were verified against all seven returned Git blob IDs.
The distinct internal AI review is recorded separately. Repeating a replay
does not add a new assertion to the totals above.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[sampling]: ward_product_sampling.md
[sign]: fixed_coupling_sign.md
[local]: local_center.md
[all]: ward_center_all_origins.md
[slabs]: ward_center_slabs.md
[clover]: ../stage30_20261124/wilson/ward/current_and_ward.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L166-L171
