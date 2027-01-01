# Conditional response of the actual spin insertion

[Color insertion theorem](INSERTION.md) · [Clover coefficients](CLOVERTREE.md) · [Signed conventions](ADAPTER.md) · [Gauge response](INTEGRATEDWARD.md) · [Construction](CONSTRUCTION.md) · [Verification](VERIFY.md)

Use the same fixed period, cutoff, coarse curve $P$ and tangent $A$
as in [the joint Wilson theorem](INTEGRATED.md). For a complex
observable $f$ write

$$
 E_{\beta,V} f =
 \frac{\int w_{\beta,c}(U(V,F)) f(U(V,F))\,dF}
      {\int w_{\beta,c}(U(V,F))\,dF}.
$$

Here the normalized fiber integral uses the full Wilson weight
including every cutoff. `Thermal.Model.averageC` is precisely this
ratio. The tree reduction is justified by [conditional
Haar disintegration](TREEHAAR.md) for invariant marks. The
unintegrated coarse links are fixed, so the overlap operator in
each integrand is $D(V)$.

## A joint limit and the derivative taken first

`Model.Reads c P f z` proves the following for the specified family
of marks $f_\beta$, in addition to fiber continuity of the undivided
weighted integrand. For each $\beta>0$, $h_\beta(t)=E_{\beta,P(t)} f_\beta$
vanishes at zero and is differentiable there. Moreover

$$
 \lim_{\beta\to\infty,\ t\to0,\ t\ne0} h_\beta(t)/t
 = z = \lim_{\beta\to\infty} h_\beta'(0).
$$

Use `Reads.response` followed by `CResponds.joint` or
`CResponds.reversed`. This is a two-parameter limit with no
assumption about which parameter approaches its endpoint faster.

Write $G(A)$ for `Tree.field A`, the four-plaquette sample of the
minimizing linear curvature in the $T_a=-i\sigma_a/2$ convention.
At each site and each component, the exact limits are as follows.

| Lean result in `Thermal.Model` | Insertion | Response |
| --- | --- | --- |
| `clover_read` | `Clover.strength` | $-G(A)/2$ |
| `physical_read` | `Adapter.physical` | $G(A)$ |
| `spin_read` | $\varphi(\mathrm{spin}(F_{\rm phys},D(V)))$ | $\varphi(\mathrm{spin}(G(A),D(1)))$ |
| `spin_row` | $\varphi((4/\beta)\,\mathrm{Equation.spinRow})$ | $-\varphi(\mathrm{spin}(G(A),D(1)))$ |

Here $\varphi$ can be any complex linear functional on the entire
finite Grassmann algebra. The factor $-1$ in the last line combines
with the [geometric quarter](CLOVERTREE.md) when comparing with the
coarse centered clover. For nonconstant fields the difference bound
there still applies. No pointwise quarter identity is assumed.

## Checks in the proof

`ConditionalLoop` extends the four correctly oriented loops to
smooth matrix functions. `ConditionalColor` proves their cancellation
using the traceless Pauli matrix at the insertion site.
`ConditionalLeaf` applies the gauge integral theorem to every
real-linear reading of the complex observable. `ConditionalClover`
assembles both real and imaginary parts. The intervening linearity
lemmas apply to undivided products. `ConditionalSpin` pulls each
overlap row through the integral, using only continuity at the cold
field because its multiplier vanishes there. The identity with the
literal spin row only needs regularity on nonzero Wilson weight.

These are readings at fixed coarse field. [The signed calculation](SIGNEDFIBER.md) includes the coarse Gaussian
and gives a global identity for one-letter amputated tests.
