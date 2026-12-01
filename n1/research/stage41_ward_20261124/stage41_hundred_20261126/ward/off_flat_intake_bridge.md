# Exact off-flat contribution to the N=42 Ward supplier

**26 November 2026.** Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, agent `ward_audit`. This is a bounded consequence of
[the complete flat-cover theorem, equation (16)](../geometry/global_flat_cover.md)
and the inherited leading-vacuum convention in
[the Ward intake, section 4](README.md#4-a-supplier-can-use-complete-signed-numerators-directly).
It adds no construction credit or operational unit.

Keep the original \(N=42\) thermal Wilson regulator, all compact links
and Majorana variables, and \(|m|\le1/2592\). Use the complement of the
complete flat cover with \(\epsilon=10^{-12}\). Its action obeys

\[
S_W(U)>\frac1{225792\cdot10^{48}}.
\tag{1}
\]

## 1. The complete central vacuum derivative

The leading vacuum is exactly \(z_0(m)=K_{42}P_m(1)>0\), with
mass-independent \(K_{42}\), as in
[Guo's pinned remainder supplier](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6a83c0ae51bc764084a36d3e99eaeb08378e8759/n1/research/shaoyang-verified-evidence-20261126/B08/ward_finite_g_remainder.md).
The original free central Wilson matrix has dimension \(12\cdot42^4\).
Its antiperiodic temporal sine gives a singular-value floor
\(\sin(\pi/42)>1/21\) for every real mass in the cap. Hence the inverse
used in the next identity is only the invertible **central free** matrix:

\[
\begin{aligned}
\left|\partial_m\log z_0(m)\right|
&=\frac12\left|\operatorname{Tr}D_W(m;1)^{-1}\right|\\
&\le \frac12(12\cdot42^4)\|D_W(m;1)^{-1}\|\\
&<6\cdot42^4\cdot21\\
&=126\cdot42^4=392073696.
\end{aligned}
\tag{2}
\]

No inverse is taken on any integration background. The complete
Pfaffian-minor definition is retained there. The same free gap supplies
the positive uniform floor

\[
z_{0,\min}\ge K_{42}\,21^{-6\cdot42^4}
=K_{42}\,21^{-18670176}>0.
\tag{3}
\]

## 2. Off-flat values and first mass derivatives

Use the notation already fixed in the geometric theorem: \(I\) is an
even occupied set in the original Majorana coordinates, and \(F(U)\)
is its original mass-independent gauge coefficient. For all such
coefficients, including full saturation, its equation (16) with
derivative order zero and one gives

\[
\begin{aligned}
&\left|\int_{\rm complement}
F(U)\operatorname{Pf}\!\big((CD_W(m;U))_{I^c,I^c}\big)
e^{-S_W(U)/g^2}\,dU\right|\\
&\qquad\le
\|F\|_\infty\,9^{18670176-|I|/2}
\exp\!\left[-\frac1{225792\cdot10^{48}g^2}\right],\\[2mm]
&\left|\partial_m\int_{\rm complement}
F(U)\operatorname{Pf}\!\big((CD_W(m;U))_{I^c,I^c}\big)
e^{-S_W(U)/g^2}\,dU\right|\\
&\qquad\le
2\|F\|_\infty\,9^{18670176-|I|/2}
\exp\!\left[-\frac1{225792\cdot10^{48}g^2}\right].
\end{aligned}
\tag{4}
\]

The integration set is independent of \(m\), as are the gauge action
and the original coefficient \(F\). The first derivative constant is
exactly the geometric theorem's \(1!\,2^1=2\). For a complete physical
source coefficient, sum the right sides over every term of its exact
original source dictionary. All spin and color contractions, both
separated scalar traces, and any coincident source coefficients remain.
Odd Majorana coefficients vanish exactly. This sum is a bound on the
complete original source coefficient, with no physical state removed.

The quotient rule, (2), and (4) give the following value and derivative
costs after division by the **same leading vacuum**:

\[
\begin{aligned}
&\left|\frac1{z_0(m)}
\int_{\rm complement}
F(U)\operatorname{Pf}\!\big((CD_W(m;U))_{I^c,I^c}\big)
e^{-S_W(U)/g^2}\,dU\right|\\
&\qquad\le
\frac{\|F\|_\infty\,9^{18670176-|I|/2}}{z_{0,\min}}
\exp\!\left[-\frac1{225792\cdot10^{48}g^2}\right],\\[2mm]
&\left|\partial_m\!\left[
\frac1{z_0(m)}
\int_{\rm complement}
F(U)\operatorname{Pf}\!\big((CD_W(m;U))_{I^c,I^c}\big)
e^{-S_W(U)/g^2}\,dU\right]\right|\\
&\qquad\le
\boxed{392073698}\,
\frac{\|F\|_\infty\,9^{18670176-|I|/2}}{z_{0,\min}}
\exp\!\left[-\frac1{225792\cdot10^{48}g^2}\right].
\end{aligned}
\tag{5}
\]

Indeed the derivative of the numerator costs \(2\) times its value
prefactor, and the derivative of \(z_0^{-1}\) costs at most
\(392073696\) times that same prefactor. Therefore

\[
2+126\cdot42^4=392073698.
\tag{6}
\]

This is a factor multiplying the **value bound**, not a claim that the
derivative is bounded by the absolute value of the signed integral.
That integral can vanish through cancellation.

## 3. The original six scaled channels

For \(0<g<1\), the remaining factors in Guo's \(a_{j,g}/z_0\) convention
are independent of \(m\). Multiply both lines of (5), and every term
of the complete source sum, by the appropriate factor:

| Original channels | Exact mass-independent factor |
|---|---:|
| \(c_1,c_2\) | \(\displaystyle\frac{3111696}{g^{28005263}\log(1/g)}\) |
| \(\tau_1,\tau_2,s_1,s_2\) | \(\displaystyle\frac{130691232}{g^{28005263}\log(1/g)}\) |

The arithmetic is

\[
42^4=3111696,\quad42^5=130691232,\quad
9(42^4-1)+8=28005263,\quad6\cdot42^4=18670176.
\tag{7}
\]

These formulas supply the actual off-flat part of each leading-vacuum
normalized value error and of each required \(\tau,s\) derivative
error. They are compatible with the Ward intake's targets \(40\),
\(1/5\), and \(1000\), provided a supplier allocates its total errors
and checks the resulting inequalities. No such named coupling has
been checked here.

The Ward quotient cancels the common physical \(z_g\) exactly, so this
use of (5) requires no actual-\(Z_m\) remainder estimate. Physical
normalization remains nonzero by the original thermal transfer theorem.
The full central, cone-core, regular-flat, and overlap contributions,
their actual Haar densities, and their complete source remainders
still have to be bounded. A mass-dependent transported gauge
coefficient would require its own additional derivative term;
the mass-independent hypothesis in (4) cannot be dropped.

In particular these off-flat estimates do not certify the complete
six-channel error budget, the full C14 source norm, a positive-coupling
interval with a numeric endpoint, or the prescribed interacting
renormalization trajectory.

### Exact arithmetic replay

```python
assert 42**4 == 3111696
assert 42**5 == 130691232
assert 6*42**4 == 18670176
assert 9*(42**4-1)+8 == 28005263
assert 128*42**2 == 225792
assert 126*42**4 == 392073696
assert 2+126*42**4 == 392073698
```
