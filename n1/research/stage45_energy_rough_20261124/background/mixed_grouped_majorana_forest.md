# Complete grouped Majorana integration with the original rough-core charges

24 November 2026, America/Los_Angeles. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, background/locality agent. Task
`stage45-energy-rough-20261124`, [Issue 91](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/91),
under parent Issue 72. Exact input:
`8316bf4e302d1e3c734f433907e174c983628666`.

This gives a complete fermionic mixed-region theorem, conditional on the
explicit scalar charges and incoming interaction envelopes below. Its
matrix, scalar Pfaffian, history transports, counterterm and elementary
source inputs are verified in the companion reference theorem. It does
not assume an inverse on a singular physical history. The actual scalar
classical compensation, generated interaction admission and critical
physical source normalization remain separate conditions.

## 1. Complete identity before any source coefficient is taken

Use exactly `L,k,c_L,kappa_L,Q_history,V,A^+` from
[grouped_history_majorana_reference.md](grouped_history_majorana_reference.md).
Write `G=(A^+)^{-1}` only for its nonsingular reference. Let `F` be the
full original source-row matrix, with sources placed on the left.
Let `V_j` contain every incoming scalar, Majorana and source coefficient.
Put the exact opposite quadratic in the same interaction:

\[
 V_j^+=V_j+\frac12\sum_x V(x)\lambda(x)^TC\lambda(x).
 \tag{1}
\]

The original composed normalized kernel is

\[
 c_L^{6V_c}
 \exp\left[-\frac1{2c_L}
 (\chi-L^{-1/2}Q_{\rm history}\lambda)^TC
 (\chi-L^{-1/2}Q_{\rm history}\lambda)\right].
 \tag{2}
\]

The complete fine Berezin integral is exactly

\[
 \begin{split}
 &c_L^{6V_c}\frac{\operatorname{Pf}(C\mathcal A^+)}
                       {\operatorname{Pf}C}\,
 \exp\left[-\frac12\chi^TC
      (c_L^{-1}I-\kappa_L^2LQ_{\rm history}GQ_{\rm history}^{\dagger})
                                                   \chi\right.\\
 &\hspace{25mm}\left.
 +\kappa_L\sqrt L\,\eta^TFGQ_{\rm history}^{\dagger}\chi
 -\frac12\eta^TFGC^{-1}F^T\eta\right]\\
 &\quad\times\mathbb E_{GC^{-1}}
 \exp V_j^+\left(
      \xi+\kappa_L\sqrt L\,GQ_{\rm history}^{\dagger}\chi
                -GC^{-1}F^T\eta,\eta\right).
 \end{split}
 \tag{3}
\]

The covariance in the expectation is the entire `GC^{-1}`. Equation
(3) is the original Gaussian completion after the exact change (1).
The scalar normalization, retained quadratic, linear physical-source
term and coincident source contact are all displayed. Their signs use
the original left-source convention.

The left side before completion is a finite Grassmann polynomial on
every finite lattice. Equation (3) has never divided by its physical
Pfaffian. If the physical precision is singular, its lower source
coefficients can cancel while its saturation coefficients remain.
The reference inverse and the exact counterterm compute that same
unnormalized polynomial. A normalized physical expectation is not
asserted until its signed physical denominator has separately been
bounded.

## 2. Actual complete source and shift constants

Retain the common coefficient radii and support exponent `a_*` in
(20) of the companion note. All norms sum individual compact coefficient
suprema before endpoints, sources and supports. They use the fine
footprint with all actual history-link tags retained.

The history coisometry has complete row, column and rooted budgets
bounded by the following explicit common number:

\[
 Q_* =144L^2(8L+3)^4
                \exp[24ks+a_*(4L+1)].                     \tag{4}
\]

Each transport has at most `8k` actual links and unfolded support
length at most `4(L-1)`. A coarse row has `L^4` entries of weight
`L^{-2}`, while a fine column has one such entry. For a fixed support
root, at most `(8L+3)^4` coarse-anchor positions are possible. These
facts prove (4); it includes complete spinor/color entry conversion.
The same bound applies to the transpose/inverse-word formula.

Let `N_eta` bound the complete weighted row, column and rooted norms
of the actual matrix `F`, with every source label and its original
positive radius included. This is a condition on a general inherited
physical source dictionary, not a replacement of it. For the universal
elementary fine-coordinate list `F=I`, a common source radius `r_eta`
has the explicit bound `N_eta=12 exp(a_*) r_eta`. A full transported
or composite source map must supply its own actual coefficient/support
budget. Arbitrary additional source interactions remain inside `V_j`.

Use the verified inverse constants and put

\[
 \begin{split}
 \Lambda&=\max\{1,\Lambda_{\rm row}+\Lambda_{\rm root}\},\\
 h_{\rm ext}&=\Lambda
                  (\kappa_L\sqrt L\,Q_*h_{\rm out}+N_\eta),\\
 h_{\rm fine}&=\sqrt{2\Lambda}+h_{\rm ext}+1,
                       \qquad h_{\rm out}>0.
 \end{split}                                               \tag{5}
\]

The full covariance has strong row, column and rooted bound `Lambda`.
The complete shift in (3) has row bound `h_ext` and rooted bound at
most `2h_ext`, by placing the root in its inverse or source/forest
factor. Multiplication by `C^{-1}` only permutes full scalar coordinates
with unit phases. The complete analytic Majorana Gram theorem therefore
bounds an original fine degree `n` by

\[
               (\sqrt{2\Lambda}+h_{\rm ext})^n
                               \le h_{\rm fine}^{n}.      \tag{6}
\]

This applies to every fine degree and every external-source degree,
including terms odd in fine variables and odd in sources. Only the
combined parity is even. Positive tree interpolation preserves the
same Gram constant; no separate sum over Wick pairings occurs.

The radius (5) is deliberately the actual strong all-compact radius.
A small GOOD mean row does not replace it on a rough insertion. In
particular this theorem does not infer that a generated all-degree
interaction controlled at a smaller GOOD radius has the global bound
at `h_fine`. For the bare grouped interaction the new term (1) is an
explicit quadratic, whose bound is already (25)--(26) of the companion.

## 3. Complete scalar and source prefactor, with its constant

Let `B_Pf` be (23) of the companion. The logarithm of every prefactor
in (3), including its exact scalar normalization, has the strong rooted
budget

\[
 \begin{split}
 B_{\rm ref}={}&B_{\rm Pf}
       +6e^{a_*}|\log c_L|+6e^{a_*}h_{\rm out}^2/c_L\\
 &+\frac32\kappa_L^2Lh_{\rm out}^2Q_*^2\Lambda
       +3\kappa_L\sqrt L\,h_{\rm out}N_\eta Q_*\Lambda
       +\frac32N_\eta^2\Lambda .
 \end{split}                                               \tag{7}
\]

There are three root placements in each matrix chain `QGQ^dagger`,
`FGQ^dagger` and `FGF^T`. The factors one half in the two quadratic
terms give the displayed coefficients. The direct charge quadratic
has six full canonical monomials per terminal site. The normalization
`6V_c log c_L` is placed on the same terminal singleton supports.
Every coarse site is embedded at its actual fine root, so (7) is a
fine-rooted bound and introduces no total-volume factor.

For any actual fine core `D`, summing only these atoms whose full
support meets `D` gives at most `B_ref |D|`; their complete exponential
has norm at most `exp[B_ref |D|]`. Retain their original support list.
This is a finite, coupling-independent cost. It does not discard the
remaining atoms, the full central prefactor or its scalar constant.
The same statement for the mandatory counterterm has the explicit
constant `B_comp` of the companion, evaluated at (5).

The coefficient norms here are in the actual raw history-link and
mass variables. At a fixed real center, lowering the common relative
radius from `s` to `r<=s` bounds the positive Taylor-degree part of a
prefactor logarithm by `(r/s) B_ref`. Its entire constant remains in
(3). A nonlocal stationary substitution requires its full independent
composition estimate; this direct-variable assertion does not imply it.

## 4. The charged mixed-region input, before gauge integration

Choose `a>0` with `1024a<=a_*`. Form the actual primitive factors
of the scalar good/rough decomposition and `exp V_j^+`. Keep their
original exclusion tags, scalar coefficient, all source marks and
full declared history supports. First group their original overlaps,
as in
[majorana_forest_before_compact_integration.md](../../stage40_connected_20261124/quartic/majorana_forest_before_compact_integration.md).

Here is the precise scalar condition needed from that decomposition.
Each resulting primitive coefficient has its own positive quadratic
envelope, original compact core, hard-test labels and a nonnegative
eventual charge. For compatible products the positive matrices add,
the original test labels unite without duplication, and their eventual
compact integration bound is at most the product of those charges.
The strong-cut rank is the original one; it is not enlarged to the
later covariance or source support. No pointwise smallness of a rare
indicator is assumed.

Evaluate every primitive's complete fine/source coefficient norm at
the actual radius (5). Multiply its coefficient prefactor by its
eventual scalar charge, including the finite ordered-list factors
from (7), (25) of the companion, and any actual global input envelope.
Call this resulting positive number `w_i`, and call its full connected
footprint `Y_i`. The quantitative input is

\[
             \epsilon=\sup_x\sum_{i:x\in Y_i}
                                w_i e^{64a|Y_i|}<\infty.    \tag{8}
\]

This is a condition on the actual unintegrated primitive list, not
on the desired output. Its zero-Majorana coefficients, original
normalizers and any scalar coefficient-energy envelopes are included.
In particular a classical scalar factor divided by `g^2` must satisfy
its actual energy/charge bound; (7) supplies no replacement for it.

The new counterterm satisfies the two interaction tests needed here:
its global bound is exactly the finite `B_comp`; its GOOD bound (26)
can be made smaller than any declared positive target by reducing the
intrinsic curvature and direct coefficient radii. For any other
generated interaction, both actual tests remain requirements. Applying
the bare case does not prove them for all later outputs.

## 5. Full fermionic forest with explicit constants

Apply the complete Majorana tree identity to each selected compatible
family before performing any compact integration. A vertex with
incidence `d` receives `d` Grassmann derivatives. It has at most
`12|Y|` fine field coordinates, because the intermediate fermions have
already been integrated exactly into (2), not removed from that
identity. Equation (6) gives the complete derivative bound

\[
 (n)_d(\sqrt{2\Lambda}+h_{\rm ext})^{n-d}
 \le h_{\rm fine}^n(12|Y|/h_{\rm fine})^d,
 \qquad
 (12|Y|/h_{\rm fine})^d e^{-32a|Y|}
       \le d!\left(\frac3{8ah_{\rm fine}}\right)^d.
 \tag{9}
\]

Every covariance edge keeps its strong coefficient atom and complete
background support. All residual contractions and source shifts stay
inside the analytic Gram bound. Thus the original core charges multiply
throughout the tree sum; they have not been consumed by a prematurely
inserted fermionic logarithm.

For `p>=2`, the exact incidence identity and its sufficient majorant are

\[
 \sum_{T\ {\rm on}\ p\ {\rm labelled\ vertices}}\prod_i d_i!
      =(p-2)!\binom{3p-3}{p-2}\le(p-2)!8^{p-1}.
 \tag{10}
\]

The singleton has no tree edge or derivative; its contribution is the
original activity norm and supplies the first term of (12).

Use the already proved source/root attachment count, now with the actual
history atom norms (21), (4), and (5). Its explicit constants are

\[
 \begin{split}
 S_a&=\left(\frac{1+e^{-a}}{1-e^{-a}}\right)^4,\\
 B_f&=\frac{18\Lambda}{(8a)^2h_{\rm fine}^2},\\
 A_f&=2^{24}(1+a^{-1})^3e^{32a}S_a^4.
 \end{split}                                               \tag{11}
\]

These are precisely the complete constants of the cited precompact
forest at parameter `a`; no change to its all-degree proof is needed.
The field count is twelve per fine footprint site, while the additional
history gauge variables have already been paid in the coefficient
radius `D_N` and all support atoms. Fine footprints sharing an actual
history variable necessarily overlap at its embedded anchor. Grouping
all declared overlaps is therefore valid, including any harmless
additional overlaps introduced by the support declarations.

The complete fermionic forest components have rooted charge norm,
at exponent `8a`, bounded by

\[
             F(\epsilon)=\frac{A_f\epsilon}{1-8B_f\epsilon},
                         \qquad 8B_f\epsilon<1.            \tag{12}
\]

This estimate includes all retained and original-source coefficients
at the radii used in (5). It is not an operator norm on the physical
massless inverse and does not require that inverse to exist.

## 6. Join every new gauge support before compact integration

Different fermionic forest components can acquire common gauge
variables through inverse, residual-contraction or shift atoms.
Group their complete declared-support overlap graph before integrating
the compact variables. Keep every old exclusion and hard-test label.
The partition into connected overlap components is unique; unpacking
it recovers the complete original family and all covariance/source
choices. This proves the exact regrouping, not only a majorant.

At norm `u` and exponent `8a`, its resulting rooted charge norm at
exponent `2a` is at most

\[
                         G(u)=\frac{u}{1-2u/a},
                                   \qquad 2u/a<1.          \tag{13}
\]

The proof is the complete rooted overlap-tree count: a vertex with
`d` children costs `|Y|^d`, paid by
`|Y|^d e^{-2a|Y|}<=d!/(2a)^d`; its labelled tree sum is bounded by
`(p-1)! 4^{p-1}`. The family symmetry factor gives (13).
Every compact variable touched by a new atom is integrated only
after this grouping. Its original strong rank remains unchanged.

If the scalar connected-integration theorem admits charged input
norm `u_0`, the following fully explicit sufficient choice gives it:

\[
 \epsilon\le\min\left\{
 \frac1{32B_f},\frac{a}{16A_f},\frac{u_0}{8A_f}\right\}.
 \tag{14}
\]

Indeed `F<=4A_f epsilon/3`, `2F/a<=1/6`, and hence

\[
                 G(F(\epsilon))
                     \le\frac85A_f\epsilon\le\frac{u_0}{5}.
 \tag{15}
\]

Equations (3), (8)--(15) are the complete mixed fermionic theorem.
They give the actual supported input for the subsequent bosonic forest,
not a collection of unrelated finite Pfaffian bounds. The scalar theorem
must still prove its assigned charges for the same physical measure.

## 7. What the new finite global cost can and cannot consume

The reference cost (7) and counterterm cost (25) have no `g^{-2}`
coefficient. If a rough history label is promoted to its enclosing
terminal `L`-cell, it covers at most `L^4` starting fine sites. Thus
their ordered-list factor is at most

\[
              \exp[L^4(B_{\rm ref}+B_{\rm comp})|D|],       \tag{16}
\]

where `|D|` now counts the original labelled cores. This upper bound
may overcount their overlaps. It neither duplicates a physical factor
nor extends a positive cut to a new source support.

For example, if the scalar proof already supplies the moving-radius
charge arithmetic of
[coupling_dependent_good_radius.md](../../stage45_20261124/compact/coupling_dependent_good_radius.md),
its inequality `C_R(1+log(1/g))^4-c_R/sqrt(g)` remains valid after
replacing

\[
             C_R\quad\hbox{by}\quad
             C_R+L^4(B_{\rm ref}+B_{\rm comp}).             \tag{17}
\]

The same explicit fourth-power coupling threshold then pays (16).
This statement is conditional on that actual scalar charge, including
its full intermediate-field measure and support accounting. It does
not supply such a charge by treating correlated history fields as
independent. A nonzero scalar classical cost `B_2/g^2` is a different
term and is not covered by (16)--(17).

## 8. Exact remaining next-input tests

The result verifies an all-compact, background-supported grouped
fermionic reference and the complete charged-forest integration around
it. It preserves the actual physical unnormalized polynomial on every
singular fiber and all original source contacts.

For C15 one still must verify (8), (14), and the strong radius (5) for
the actual generated interaction after the scalar integration. The
coherent GOOD mean below `1/8` does not prove the strong global-radius
test. A full stationary/coarse composition must also carry these raw
history atoms into the actual next analytic domain with its support
constants. Finally the physically normalized source dictionary and
signed terminal denominator remain their distinct C14 tests.

These requirements are not hidden in the word “rough”. In particular
the present argument does not infer complete next-input membership,
an interacting mass trajectory or an extra milestone point.
