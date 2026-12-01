# Guo's complete complement bound supplies half the N=42 Ward budget

**26 November 2026.** Human operator: Li Botao. Author of this
normalization and budget calculation: ChatGPT, GPT-6 Astra Pro,
agent `ward_audit`. The two new physical estimates used below are
**Guo Shaoyang's contributions**, pinned to PR163 at
`eb8655d04b08774af1b821c6e361fc0df7cdf431`:

- [Global tree/Haar upper bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/eb8655d04b08774af1b821c6e361fc0df7cdf431/n1/research/shaoyang-verified-evidence-20261126/B08/ward_global_tree_haar_upper.md).
- [Original six-channel curvature power](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/eb8655d04b08774af1b821c6e361fc0df7cdf431/n1/research/shaoyang-verified-evidence-20261126/B08/ward_six_channel_curvature_power.md).

The region here is the **entire complement of Guo's actual sixteen
central gauge-saturated charts**, including noncentral regular flats.
It differs from the complement of the full-flat cover in the earlier
off-flat bridge. No field, source, harmonic contribution, contact term,
or signed Pfaffian coefficient is changed.

## 1. Exact imported constants and coupling powers

Use Guo's notation \(V=42^4\), \(M=3V-3\), \(P=3\cdot42\cdot41\),
\(L_W=(MP+6\cdot42^2)/2\), \(A=1/(2\sqrt\pi)\), and the central-chart
cutoff \(\eta\). Their exact values give

\[
\begin{gathered}
V=3111696,\quad M=9335085,\quad P=5166,\\
L_W=24112529847,\qquad 2L_W=48225059694,\\
\eta^{-1}=16(2\cdot42^2)\,10^{11}
=5644800000000000,\\
\frac{9V-3}{2}=\frac{28005261}{2},\qquad
\frac{3M}{2}=\frac{28005255}{2}.
\end{gathered}
\tag{1}
\]

Guo's theorem, applied at inverse coupling \(1/(2g^2)\), proves

\[
\int_{\rm complement}e^{-S_W/(2g^2)}\,dU
\le
A^M\eta^{-6}
\left(\frac1{16}+216\,2^{3M/2}\right)
(2L_W)^{(9V-3)/2}g^{9V-3}.
\tag{2}
\]

For each of the **six original unnormalized** Ward insertion
amplitudes \(J_i\), Guo's second theorem gives, uniformly in the original
mass cap,

\[
|J_i(U,m)|
\le 2\sqrt{p_{\rm sink}p_O}\,42^3 S_W(U)\,9^{6V-1},
\qquad \sqrt{p_{\rm sink}p_O}\le6.
\tag{3}
\]

The plane counts and both shifted-sink coefficients belong to the
original source convention. In particular each centered time shift
has absolute coefficient \(1/2\), already included in (3).

The pointwise inequality
\(S_W e^{-S_W/g^2}\le(2g^2/e)e^{-S_W/(2g^2)}\)
and (2) supply the exact power \(g^{9V-1}\) for the original source
integral over this whole complement. This cancels its numerator
normalization because

\[
2+(9V-3)=9V-1=28005263=9(V-1)+8.
\tag{4}
\]

## 2. One explicit constant for all six leading-vacuum-normalized errors

Keep Guo's positive leading vacuum \(z_0(m)=K_{42}P_m(1)\) and its
uniform lower bound \(z_{0,\min}>0\). Define the following sufficient
constant; its numerator is an explicitly factored positive integer:

\[
\boxed{
C=
\frac{
2604\,42^8\,9^{18670175}
(5644800000000000)^6
2^{14002628}
(48225059694)^{14002631}
}{z_{0,\min}}.
}
\tag{5}
\]

Here \(42^8=9682651996416\). To verify every rounding in (5),
use \(A<1\), \(4/e<2\), \(42^{3+4}\le42^8\), and
\[
\begin{aligned}
\frac1{16}+216\,2^{28005255/2}
&<217\,2^{14002628},\\
(48225059694)^{28005261/2}
&<(48225059694)^{14002631},\\
2\cdot6\cdot217&=2604.
\end{aligned}
\tag{6}
\]

The original scaled numerator \(a_{j,g}\) uses \(42^4\) for \(c_j\)
and \(42^5\) for \(\tau_j,s_j\), followed by division by
\(g^{28005263}\log(1/g)\). Denote its complement contribution by
restricting this same integral to the region in (2). Equations
(2)--(6) prove the **actual integrated** uniform bound

\[
\boxed{
\left|\frac{a_{j,g}^{\rm complement}(m)}{z_0(m)}\right|
<\frac{C}{\log(1/g)},\qquad 0<g<1.
}
\tag{7}
\]

This is a bound for each original signed coefficient, obtained by
bounding its absolute integral. It does not assert a sign for its
integrand. All complete Pfaffian cofactors remain valid on singular
backgrounds.

On the complex mass circle of radius \(1/2\) about any real mass in
the cap, \(\|D_W\|<9\). Applying Cauchy's formula to the same
cofactor retains the factor \(S_W\) in (3) and costs exactly \(2\)
for its first mass derivative. The complement is independent of mass.
The central free gap gives

\[
|\partial_m\log z_0|
<126\cdot42^4=392073696.
\]

The full quotient derivative therefore satisfies

\[
\boxed{
\left|\partial_m\!
\left(\frac{a_{j,g}^{\rm complement}(m)}{z_0(m)}\right)\right|
<
\frac{392073698\,C}{\log(1/g)}.
}
\tag{8}
\]

The number \(392073698=2+392073696\) multiplies the value-bound
prefactor; it does not multiply the actual signed integral, which
may vanish. The numerator and leading-vacuum mass derivatives are
both included.

## 3. Concrete allocation to the enlarged Ward intake

The single sufficient condition

\[
\boxed{\log(1/g)\ge784148\,C}
\tag{9}
\]

spends strictly less than one half of each required \(\tau,s\) budget:

\[
\frac1{784148}<\frac1{10},\qquad
\frac{392073698}{784148}
=\frac{196036849}{392074}<500,
\]
\[
500\cdot784148-392073698=302>0.
\tag{10}
\]

Thus this **entire central-chart complement** has scaled value error
less than \(1/10\) in every original channel and scaled derivative
error less than \(500\) in each of the four required \(\tau,s\)
channels. Their leading complement coefficients vanish as
\(g\downarrow0\) by (7), so these contributions are indeed errors
relative to the leading full coefficients.

The still-needed central-chart calculation can consequently use:

| Contribution inside the actual central-chart union, relative to the full leading channel | Remaining sufficient bound |
|---|---:|
| Each \(c\)-value error | \(399/10\) |
| Each \(\tau,s\)-value error | \(1/10\) |
| Each \(\tau,s\) first mass-derivative error | \(500\) |

With these additional bounds, summing the two complementary regions
meets the [enlarged Ward intake](README.md#3-larger-sufficient-input-for-the-actual-original-ward-zero):
\(40\), \(1/5\), and \(1000\), respectively. No numerical bound on
either \(c\) mass derivative is needed.

The common actual vacuum cancels in the exact Ward quotient, so the
calculation needs no actual-\(Z_m\) remainder estimate. It remains a
statement in the \(a_{j,g}/z_0\) normalization: a numerical lower
bound for the physically normalized determinant, or the complete
C14 source norm, still has its separate normalization obligations.

Guo's new theorem therefore controls the full complement, including
the noncentral regular-flat contribution that obstructed an
exponential estimate. The central annulus, cone core, actual chart
densities, and source comparison inside those charts remain to be
quantified. If overlapping charts are used there, their partition
and overlap accounting must be explicit. Condition (9) is not a
certificate for the complete interacting Ward error, a named full
Ward coupling interval, or the prescribed running trajectory. No
construction point or additional operational unit is claimed.

## Exact arithmetic replay

Run `python -I -B verify_complement_intake.py`.
The helper verifies all integer constants, half-exponent roundings,
the coupling-power cancellation, and the strict budget inequalities.
It exports the huge constant as exact integer factors, without
replacing it by a floating estimate or expanding millions of digits.
The two imported analytic bounds are explicitly recorded as inputs;
the finite helper is not a numerical integration of the measure.
