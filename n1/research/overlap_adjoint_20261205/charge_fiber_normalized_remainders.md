# Normalized local-action remainders on the complete charge fiber

Issue #305; task `overlap-adjoint-20261205`; adjoint-overlap C14/C15/C18.
Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro, `/root`.
Input main: `e845c9e2142ea5f679c229685ccc703efa0a819e`.
The new [charge-fiber theorem](charge_fiber_poincare_and_source_control.md)
is a concurrent supplier by `/root/source_integrability`; its hypotheses
and conditional, first-lift scope are retained here. Distinct internal AI
review is recorded separately. No score change is asserted.

## 1. Exact normalized comparison

Use every one of the `2^M` charge choices from
[the first-lift orbit](first_lift_index_translation.md). The variables
`X_i`, conditional success probabilities `p_i`, and finite differences
`Delta_i` retain that source's definitions. The first-lift scalar measure
uses the complete positive `Pf(C L_m)`, including at `m=0`. All exterior
links and preserved data are fixed only for this conditional calculation.
They are not removed from the original gauge integral.

Assume the actual conditional probabilities satisfy the proved influence
condition: for every `i`, the sum over `j != i` of the largest change in
`p_i` caused by flipping `X_j` is at most `1/2`. This is supplied either by
the all-coupling spacing theorem or by the full-orbit large-beta theorem
in the companion note. Suppose also that the actual conditional odds are
bounded above by `u`; this is the companion's explicit one-flip bound.

For this section `w_exact` and `w_retained` denote the two strictly positive
weights on this same finite orbit. The gauge action, Haar factors and collar
factors agree in them. Their scalar Majorana logarithms may differ. Let
`epsilon_rem` be any nonnegative number satisfying

\[
 \sup_i\sup_{X_{-i}}
 \left|\Delta_i\log\frac{w_{\rm retained}}{w_{\rm exact}}\right|
 \le\epsilon_{\rm rem}.
 \tag{1}
\]

Here `X_{-i}` means all the original charge choices other than `X_i`, held
fixed when taking the stated difference. For every complex-valued complete
source coefficient `f` on this orbit,

\[
\boxed{
 \left|\mathbb E_{\rm retained}f-\mathbb E_{\rm exact}f\right|
 \le 2\min\left\{
       \tanh\frac{\epsilon_{\rm rem}}4,
       u(e^{\epsilon_{\rm rem}}-1)
       \right\}
       \sum_{i\ {\rm active}}\sup|\Delta_i f|.
 }
 \tag{2}
\]

Both expectations in (2) divide by their own complete conditional
partition functions. In particular the first term gives

\[
 \left|\mathbb E_{\rm retained}f-\mathbb E_{\rm exact}f\right|
 \le\frac{\epsilon_{\rm rem}}2
       \sum_{i\ {\rm active}}\sup|\Delta_i f|.
 \tag{3}
\]

No influence hypothesis is required for the retained weight.
The comparison method is the classical Dobrushin coupling method; see
Rebeschini and van Handel, [Corollary 2.6](https://arxiv.org/abs/1308.4117).
The finite proof below supplies its full normalization and the sharper
rare-insertion constants used for this actual first-lift application.

### Proof, including normalization

For two Bernoulli laws whose log odds differ by at most
`epsilon_rem`, maximizing their probability difference over the original
positive odds gives exactly `tanh(epsilon_rem/4)`. If the original odds
are at most `u`, the same difference is at most
`u(exp(epsilon_rem)-1)`. For a positive odds multiplier the latter follows
from

\[
 \frac{x e^h}{1+x e^h}-\frac{x}{1+x}
 =\frac{x(e^h-1)}{(1+x)(1+x e^h)},
 \qquad 0\le h\le\epsilon_{\rm rem},\quad 0<x\le u.
 \tag{4}
\]

For a negative multiplier its absolute difference is bounded by
`x(1-exp(-epsilon_rem))`, which is smaller than the displayed upper
bound. The unrestricted maximum in the positive case occurs at
`x=exp(-h/2)` and equals `tanh(h/4)`.

Couple the two continuous-time single-coordinate refresh chains, with
unit rate for each coordinate. At each refresh use the maximal coupling
of their two Bernoulli conditional laws. A stationary joint law exists
on the full finite product. Its marginals are the two required normalized
laws, since each positive-weight refresh chain is irreducible.

Stationarity at coordinate `i` states that its mismatch probability equals
the expected mismatch just after its refresh. Change the other coordinates
one at a time in the exact conditional probability. The triangle inequality
bounds this expectation by the uniform conditional-probability difference
in (4), plus the sum of the exact influences times the corresponding
coordinate mismatch probabilities. The largest mismatch therefore is at
most twice the uniform conditional-probability difference. Finally,
changing the coordinates one at a time in `f` bounds its difference by
the sum of `sup|Delta_i f|` over the mismatched coordinates. Taking the
stationary expectation proves (2), also for complex `f`. No separate
estimate of either partition function enters the proof.

## 2. An actual Majorana remainder with no volume factor

Use the local densities `a_x` and their length-`R` truncations from
[the complete first-lift logarithm](first_lift_local_action.md). Retain
the original gauge and collar weights exactly, and replace only
`sum_x a_x` by the finite polynomial sum `sum_x a_x^[R]`. The latter is
real on the physical fields, so exponentiating it gives a strictly
positive retained scalar weight on every charge choice.

The locality source gives an error at most `C exp(-eta R)` at each fine
site. If a charge flip changes a finite support and a site is at
fine-grid distance `d` from that support, a truncation of length less than
`d` is unchanged. Its omitted difference is therefore bounded by

\[
 \left|\Delta_i(a_x-a_x^{[R]})\right|
 \le 2C e^\eta e^{-\eta\max(R,d)}.
 \tag{5}
\]

The harmless `exp(eta)` accounts for the integer truncation at `d-1`.
For the support endpoint set already fixed by the insertion, summing
the last bound over the full thermal torus gives the explicit estimate

\[
\begin{aligned}
 \sup\left|\Delta_i\sum_x(a_x-a_x^{[R]})\right|
 &\le
 2C e^\eta |\operatorname{supp}_i|
 \left(\frac{1+e^{-\eta/2}}{1-e^{-\eta/2}}\right)^4
 e^{-\eta R/2}\\
 &\le C_\epsilon e^{-\eta R/2}.
\end{aligned}
 \tag{6}
\]

The first inequality uses `max(R,d) >= (R+d)/2` and the complete
four-dimensional lattice sum. The second absorbs only the fixed support
cardinality and the displayed constants into the existing insertion
constant. It introduces no factor depending on `N` or `M`.

Thus (2) applies to an actual, proved polynomial local-action remainder
with `epsilon_rem = C_epsilon exp(-eta R/2)`. Each power in the first-lift
series is kept intact; no expansion into absolute individual path weights
is used. All fine spinor and color coordinates remain in each trace.

## 3. All terminal source degrees and the rare-insertion gain

Let `I_J` be any original terminal source coefficient, with its original
even degree `|J|`; the empty coefficient is the vacuum. The companion
source theorem uses the original blocking width `b`,
`r_1=12(N/3)^4`, and proves on this unchanged orbit

\[
 \sup\left|\Delta_i\frac{I_J}{\operatorname{Pf}(CL_m)}\right|
 \le C_\epsilon\,2^{-r_1/2}
       \left(\frac{b+1}{2b}\right)^{|J|/2}.
 \tag{7}
\]

Its proof includes every contact pairing and every raw Pfaffian minor,
including zero-mode saturation. Apply (2) to precisely the coefficient
`I_J/Pf(C L_m)`. With the insertion tolerance fixed to `pi^2/10`, the
companion's action estimate gives

\[
 u\le C_\epsilon e^{-17\pi^2\beta/10}.
 \tag{8}
\]

There are at most `N^4` active insertions. Whenever the companion's
influence threshold holds and `beta >= 3 log(N)/pi^2`, equations
(2), (7), and (8) imply

\[
\boxed{\begin{aligned}
 &\left|
  \mathbb E_{\rm retained}\frac{I_J}{\operatorname{Pf}(CL_m)}
 -\mathbb E_{\rm exact}\frac{I_J}{\operatorname{Pf}(CL_m)}
 \right|\\
 &\quad\le
 2C_\epsilon^2(e^{\epsilon_{\rm rem}}-1)
 N^{-11/10}\,2^{-r_1/2}
 \left(\frac{b+1}{2b}\right)^{|J|/2}.
\end{aligned}}
 \tag{9}
\]

Here the two occurrences of `C_epsilon` may be enlarged to their common
maximum. The power is exact: `4-(17/10)3=-11/10`. This is a statement
about the stated coupling domain; it does not solve the physical
running-parameter problem C16.

Equation (9) can also use a two-loop or three-loop calculation if that
calculation proves the actual per-flip remainder (1). For example a
proved bound `K_2 beta^(-3)` or `K_3 beta^(-4)` is inserted directly in
`exp(epsilon_rem)-1`. These powers are explicit hypotheses on a remainder,
not an assertion that continuum coefficients furnish lattice remainder
bounds. The length truncation (6) is the unconditional first-lift supplier
proved here.

If a calculation also changes a source coefficient, add its uniform
conditional coefficient error to the right side of (2). This follows by
inserting the old coefficient inside the new normalized expectation and
then applying the triangle inequality. The source family is not restricted
to the top coefficient.

## 4. Exact boundary of the result

The orbit comparison is uniform in its admissible fixed exterior and
therefore may be integrated over the *same* exterior marginal. It does
not compare two separately reweighted exterior marginals without a
further theorem. Its first-lift normalization is also not the original
massless vacuum normalization. The latter is exactly

\[
 \frac{Z_0}{Z_L}=\mathbb E_L\operatorname{Pf}(CS),
 \qquad S=1-Q_3L_m^{-1}Q_3^*,\quad m=0,
 \tag{10}
\]

with the unchanged remaining coarse gauge integration. The expectation
on the right may vanish on individual index fibers and has no uniform
lower bound in this packet. Dividing (9) by an unproved lower bound for
(10) would invalidate its source interpretation. C14, C18, and B08.5
therefore remain open. The result supplies an actual normalized
conditional mechanism for using analytic remainder estimates, with all
charge choices and source coefficients retained.

The companion [exact finite replay](check_charge_fiber_normalized_remainders.py)
checks complete rational binary laws, influence orientation, coupling
comparison, and source-coefficient error bookkeeping. Such a replay does
not evaluate the original gauge integral or certify the unresolved
massless normalization.

Signed: ChatGPT GPT-6 Astra Pro, `/root`.
