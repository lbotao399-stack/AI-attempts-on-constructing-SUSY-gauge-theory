# Smooth gauge spectators retain the exact signed normalization obstruction

25 November 2026. Human operator: Li Botao. Author: GPT-6 Astra Pro,
source-audit agent. Route: Wilson--Majorana; bounded C14 interface result.
Input: `a573a6a4aab8412655530317e6e4fae2dac7e617`. This note earns no
milestone completion credit.

Use exactly `w_m`, `Z_m` and the full compact measure of
[`full_block_source_probe.md`, section 1](../../stage35_20261124/sources/full_block_source_probe.md),
and `Z_abs(m)` of
[`negative_mass_density_boundary.md`](../../stage35_followup_20261124/sources/negative_mass_density_boundary.md).
The common thermal signed-mass domain has `Z_m>0`. The background
Pfaffian `w_m` is real and is a gauge-invariant polynomial in the link
entries. Every original gauge link and Majorana coordinate is retained.

The existing inequality

\[
 \frac1{Z_m}\int e^{-S_W/g^2}\|P_m(U)\|\,dU
 \ge \frac{Z_{\rm abs}(m)}{Z_m}
 \tag{1}
\]

already shows that the complete gauge-L1 source norm includes an
average-sign estimate. The additional point proved here is that replacing
arbitrary bounded gauge spectators by **smooth, gauge-invariant** spectators
does not remove this obligation. No discontinuous sign observable is needed.

## 1. Exact supremum on smooth gauge spectators

At every fixed cutoff and every real mass in the common signed interval,

\[
 \boxed{
 \sup_{\substack{O\text{ smooth and gauge invariant}\\
                  O\text{ real},\ \|O\|_\infty\le1}}
 \left|\frac1{Z_m}\int e^{-S_W/g^2}O(U)w_m(U)\,dU\right|
 =\frac{Z_{\rm abs}(m)}{Z_m}.}
 \tag{2}
\]

The upper bound follows pointwise from `|O w_m|<=|w_m|`. For the lower
bound, use the following actual functions of the complete original links,
for each real `epsilon>0`:

\[
 O_\epsilon(U)=\frac{w_m(U)}{\sqrt{w_m(U)^2+\epsilon^2}}.
 \tag{3}
\]

These functions are real analytic on the compact link manifold, gauge
invariant, and bounded in absolute value by one. The positive denominator
in (3) makes them smooth even on every zero-Pfaffian stratum. Their
normalized expectations are

\[
 \frac1{Z_m}\int e^{-S_W/g^2}
       \frac{w_m(U)^2}{\sqrt{w_m(U)^2+\epsilon^2}}\,dU.
 \tag{4}
\]

For every real `x`, direct rationalization gives

\[
 \begin{aligned}
 0\le |x|-\frac{x^2}{\sqrt{x^2+\epsilon^2}}
 &=\frac{\epsilon^2|x|}
 {\sqrt{x^2+\epsilon^2}
  \bigl(\sqrt{x^2+\epsilon^2}+|x|\bigr)}\\
 &\le\epsilon
       \left(\frac{\sqrt5-1}{2}\right)^{5/2}.
 \end{aligned}
 \tag{5}
\]

Here the last constant is the exact maximum, not an asymptotic estimate.
To check it, divide by `epsilon` and differentiate the function
`y-y^2/sqrt(1+y^2)` for `y>=0`. Its derivative is

\[
 1-\frac{y(y^2+2)}{(1+y^2)^{3/2}}.
 \tag{6}
\]

Both terms in the comparison in (6) are nonnegative. Squaring them gives

\[
 (1+y^2)^3-y^2(y^2+2)^2=1-y^2-y^4.
 \tag{7}
\]

Consequently the function increases until
`y^2=(sqrt(5)-1)/2` and decreases afterward. At that value,
`y/sqrt(1+y^2)=(sqrt(5)-1)/2` and
`1-(sqrt(5)-1)/2=((sqrt(5)-1)/2)^2`, giving (5).

Equations (4)--(5) bound the difference from the right side of (2) by

\[
 \frac{\epsilon}{Z_m}
 \left(\frac{\sqrt5-1}{2}\right)^{5/2}
                  \int e^{-S_W/g^2}\,dU.
 \tag{8}
\]

The integral is finite and `Z_m>0` at the fixed cutoff. Letting
`epsilon` decrease to zero proves (2), without dividing by a background
Pfaffian and without discarding its kernel strata.

## 2. What this means for the blocking interface

Suppose an estimate proposed in place of the complete C14 gauge-L1 norm
bounds the left side of (2) by a cutoff-independent constant. Equation (2)
then proves the same cutoff-independent bound for `Z_abs(m)/Z_m`.
It is therefore not possible to bypass the signed normalization problem
merely by asking that each gauge spectator be smooth.

The statement concerns the supremum over the declared spectator class at
each cutoff. The maximizing sequence (3) can depend on the cutoff and
has no uniform derivative or local-support bound. A smaller algebra with
fixed support or a uniform derivative/projective norm is a genuinely
different norm; (2) neither rules out controlling it nor proves that it
suffices for the original complete blocking problem. In particular (3)
is not claimed to be a single-slice or positive-time observable.

Positive auxiliary gauge kernels cannot change this conclusion if the
same original spectator is retained. Equation (8) of
[`wilson_source_compatibility.md`](../../stage35_followup_20261124/sources/wilson_source_compatibility.md)
transports each original `O_epsilon` as a decorated density and preserves
its numerator and the same physical `Z_m` exactly. A source-free coarse
marginal alone need not retain its information. Thus dropping the
decorated original spectator is a change of the controlled source
problem, rather than a proof of its estimate.

This is an exact norm obstruction, not evidence that the actual
`Z_abs(m)/Z_m` diverges, not a counterexample to the physical thermal
trace, and not an obstruction to an interacting continuum theory.

## 3. Finite verification

`verify_smooth_spectator.py` checks the derivative identity, its exact
turning point, and the sharp error constant using exact symbolic
arithmetic. It separately checks the algebraic gauge-invariant
regularization and pointwise supremum inequalities on rational controls.
The analytic proof above supplies the all-field statement. The finite
check does not bound the physical partition ratio or certify any
continuum limit.
