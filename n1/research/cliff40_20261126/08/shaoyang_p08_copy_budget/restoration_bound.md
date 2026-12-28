# Exact positive multiplicity sum for the supplied W5 activities

Author: OpenAI ChatGPT, GPT-6 Astra Pro, `/root/forced_route`.
Human operator: Shaoyang Guo. This is an analytic contribution, not a
separate review. Existing Issue #142 owner Li Botao is unchanged.

Source main: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Read-only source checkout: `/tmp/shaoyang-susy-20261201-08`, observed head
`2a303587ee6011021006905c0d2c222cb59a3f65` (PR #249).

## 1. Inputs and an important scope distinction

Write `W5` for
`n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md`.
The exact inherited references are its complete coefficient norm (2),
submultiplicativity (3), `Ready` hypothesis (17), connected logarithm
tail (20), restored alphabet and `manyW` (33)--(34), and restoration
(35)--(37). The original October source is
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`,
`YM/Push/ABSOLUTE_SUMS/Omissions.lean` and `Copies.lean`, as identified
in the source packet and `04_large_field.md` section 6.7.

The following theorem concerns **already supplied actual activities**,
with their original complete support and complete coefficient norms.
It does not construct a physical activity representation. In particular,
the powers of an integrated activity and an expectation of powers of a
configuration-level random amplitude are different objects. The original
W5 restoration theorem does not declare different physical warning events
independent. A Bernoulli example comparing `p` with `p^n` cannot by itself
refute W5 (35)--(37).

If an activity is bounded by a posterior integral, that integral must
retain the full physical body and its actual denominator. The following
argument does not replace it by a Gaussian warning probability. All
original eligibility tests and hard flags remain in the activity; no
derivative of a hard flag is asserted.

## 2. The improved statement

Retain the hypotheses

\[
\begin{gathered}
\operatorname{Ready}(X,B,b,A+\delta',\gamma,\delta,q),\\
\operatorname{Hit}(Y,B,d,A+\delta',c),\qquad
A\ge0,\quad\delta'>0,\quad t\ge1,\quad\mu\ge0.
\end{gathered}
\tag{F1}
\]

In particular the full `Ready` definition is W5 (17): its own
independent reserve is `delta`, it has `0 <= q < 1`, and its input
support exponent is `A + delta' + delta`. All supports are nonempty.
The `Hit` bound is an actual sum over all labels whose support contains
the chosen site, not a sum over labels merely anchored there.

Put

\[
\lambda=t e^\mu c+\frac{t\gamma}{1-q},\qquad
\eta_* = e^\lambda-1,\qquad
q_* =\frac{4(2B+1)^4\eta_*}{\delta'}.
\tag{F2}
\]

Assume `q_* < 1`. If `lambda = 0`, all the following sums vanish.
Otherwise, for every site `x` and nonnegative integers `m,r`, the full
connected restored-copy family restricted to at least `m` total copies
and at least `r` original forced copies obeys

\[
\boxed{
\sum_{\substack{\text{connected copies hitting }x\\
                 \operatorname{card}\ge m\\
                 \#\text{original forced copies}\ge r}}
e^{A\operatorname{coverNumber}(B,\mathrm{full\ support})}
|\operatorname{manyW}|_{h,\rho}
\le t^{-m} e^{-\mu r}\frac{\eta_*}{1-q_*}.}
\tag{F3}
\]

Take `r=1` for the forced restoration target of W5 (36). A missing-log
cluster atom is not counted as an original forced copy. There is no
new `sigma` hypothesis. The meaning of `q` is the inherited unforced
cluster ratio, not a bare warning probability.

The norm and supports include all retained Majorana generators, original
odd/commuting source tags, contacts and saturation, exactly as in W5 (2).
Constants are period independent only when the stated actual input
budgets are period independent. Gauge locality, symmetry and the exact
physical restoration identity remain hypotheses.

## 3. Proof, including support and factorial bookkeeping

The restored alphabet is the disjoint union of original forced labels
and missing-log cluster labels, as in W5 (34). Give its atoms nonnegative
complete norm majorants `g_i`. A forced atom has majorant `d_i`; a
missing-log cluster has the full norm of its original signed connected
term. Its support is the union of all occurrence supports.

W5 (20), at outgoing exponent `A + delta'` and tail index zero,
gives a `Hit` bound `gamma/(1-q)` for the cluster atoms. No translation
from an origin bound is performed here. Set `mu_i=mu` on original
forced atoms and zero on cluster atoms, and let

\[
z_i=t e^{\mu_i}g_i.
\]

The combined tilted atoms have

\[
\sup_x\sum_{i:x\in Z_i}
 e^{(A+\delta')\operatorname{coverNumber}(B,Z_i)}z_i
\le\lambda.
\tag{F4}
\]

Choose a site in each nonempty `Z_i`. Since the exponential weight is
at least one, (F4) implies `0 <= z_i <= lambda` for every atom.
The entire positive multiplicity sum for that one atom is exactly

\[
\sum_{n=1}^{\infty}\frac{z_i^n}{n!}=e^{z_i}-1.
\tag{F5}
\]

For `0 <= z <= lambda`,

\[
e^z-1\le\frac{e^\lambda-1}{\lambda}z.
\tag{F6}
\]

This follows, including at `z=0`, from monotonicity of
`(e^z-1)/z = int_0^1 e^(sz) ds`. Thus the new scalar distinct-atom
weights `a_i=e^(z_i)-1` have `Hit` budget `eta_*` at precisely the
same exponent `A + delta'`.

For any finite distinct set of atoms, Tonelli and (F5) sum all positive
multiplicities into `product_i a_i`. The full support of a set of
copies is the union of its distinct atom supports. Repeating an atom
does not change this union or multiply its support weight by its
copy count. Conversely, each occurrence retains its own `n_i!` in
`manyW`; none is dropped in (F5).

Apply the original positive connected-distinct-set tree estimate to
the `a_i`. Its root sum is the actual `Hit` budget `eta_*`.
For a support `Z`, child hits cost at most
`(2B+1)^4 eta_* coverNumber(B,Z)`. The separate support reserve
`delta'` pays the children factorial by W5 (23); the parent-map count
is bounded by `j! 4^j` as in W5 (24). The resulting ratio is exactly
`q_* = 4(2B+1)^4 eta_*/delta'`, and the complete connected sum is
at most `eta_*/(1-q_*)`. This is the same positive distinct-set
estimate invoked after W5 (37); no graph cancellation or new
factorization of the physical conditional law is used.

For a selected copy configuration, the tilt is
`t^card exp(mu * number_of_original_forced_copies)`. On the target
family it is at least `t^m exp(mu*r)`. Removing that factor proves
(F3). Complete even-algebra submultiplicativity proves the statement
for the physical source polynomial from the scalar majorant.

## 4. A fully rational improvement of the displayed #142 constant

Use the exact admissible choice in
`n1/research/cliff40_20261126/08/interacting_forced_invoices.md`
(25)--(27), and denote its allowance by `eta_0`:

\[
\begin{gathered}
t=2,\quad q\le\tfrac12,\quad
0<\eta_0\le\min\{\tfrac14,\delta'/[16(2B+1)^4]\},\\
e^\mu c\le\eta_0/16,\qquad\gamma\le\eta_0/32.
\end{gathered}
\tag{F7}
\]

Then `lambda <= eta_0/4 <= 1/16`. The elementary series inequality
`exp(s)-1 <= s/(1-s)` for `0 <= s < 1` gives

\[
\eta_*\le\frac{\eta_0}{4-\eta_0}
\le\frac4{15}\eta_0,
\qquad q_*\le\frac1{15}.
\tag{F8}
\]

Consequently

\[
\boxed{
\text{left side of (F3)}
\le\frac27\,2^{-m}e^{-\mu r}\eta_0.}
\tag{F9}
\]

The source's displayed (27), for `r=1`, was
`(4/3) 2^(-m) exp(-mu) eta_0`. Formula (F9) improves that displayed
constant and retains all supports/factorials. It should not be described
as comparing against an optimally retuned older bound: part of the
gain also uses the source's explicitly unused reserve.

This does not establish the physical `c`, `Ready`, source chart or
effective interacting input required to invoke restoration.
