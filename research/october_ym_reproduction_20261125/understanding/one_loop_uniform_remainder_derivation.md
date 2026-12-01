# Uniform matrix inverse and bubble error behind the one-loop coefficient

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `ym_proof_understanding`.
Date: 25 November 2026.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.
Primary source: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`,
as included in `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.

This calculation expands the actual analytic supplier
`Jam.rebounds → Fiesta.invDiff → Fleet.cool0 → Fleet.brass →
Fleet.haloControl → Rally.shell → astronomy`. The symbols, finite matrix
spaces, regulator and source-family parameters are those of the submission.
The determinant and angular integrations are in
[the coefficient calculation](one_loop_coefficient_derivation.md).
The complete Ward argument and the same coefficient's finite-volume/history
passage are in [the supplier calculation](one_loop_supplier_provenance.md).

The exact conclusion reconstructed here is the uniform two-term error
`D / flay k^3 + D*μ^2 / flay k^6`, together with its actual full-matrix
coercivity input. This proves neither the construction of every admissible
metric bed nor the separate complete kinetic-jet identification.
It is a source calculation, not a Lean replay.

## 1. What the weighted derivative contract says

In `Loops/UniformMatrix.lean`, `vflux U` is the operator norm of the entire
finite complex matrix `U` for the Euclidean norms on its domain and range.
The source proves

\[
\operatorname{vflux}(U V)
\leq\operatorname{vflux}(U)\operatorname{vflux}(V),
\qquad
|\operatorname{tr}U|
\leq(\operatorname{Fintype.card}\alpha)\operatorname{vflux}(U)
\]

for a square matrix indexed by the complete finite type `α`. The cardinal
factor is the full trace size.

In `OneLoop/Weights.lean`, `jarY n U` is the raw `n`th derivative at zero
of the matrix-valued real function `U`, with every derivative evaluated
on the unit real direction. Thus `jarY 0 U = U 0`. `Prick U` states
analyticity at zero. The contract `Jam r U A` is

\[
\operatorname{Prick}U,
\qquad
\forall n\in\{0,1,2\},\quad
r^n\operatorname{vflux}(\operatorname{jarY}(n,U))\leq A.
\tag{1}
\]

For an arbitrary index type `ι`, `Fiesta ρ T U` means exactly

\[
\begin{aligned}
&\exists C\geq0,\quad
\forall i:\iota,\quad 0\leq\rho(i),\quad 0\leq T(i),\\
&\hspace{33mm}
\operatorname{Jam}\bigl(\rho(i),U(i),C\,T(i)\bigr).
\end{aligned}
\tag{2}
\]

The one constant `C` precedes every member of the family. The analytic
neighborhood of zero may depend on `i`. Uniformity of the derivatives in
(2) does not assert one common neighborhood radius for all matrices.
[Norm and full trace][matrix] · [Exact derivative contracts][weights]

## 2. The complete inverse derivative and its explicit cost

Use exactly the local symbols of `Jam.rebounds`:
`Jam r X (A*a)`, `a > 0`, `r ≥ 0`,
`IsUnit (X 0).det`, and

\[
\operatorname{vflux}\bigl((X(0))^{-1}\bigr)\leq\frac{C}{a}.
\tag{3}
\]

Its local function is `Y t = (X t)⁻¹`. The determinant is continuous
and nonzero at zero, so `Y(t)X(t)=1` on a neighborhood of zero.
All following identities are derivatives at zero of that exact identity:

\[
\begin{aligned}
\operatorname{jarY}(1,Y)
&=-Y(0)\operatorname{jarY}(1,X)Y(0),\\
\operatorname{jarY}(2,Y)
&=2Y(0)\operatorname{jarY}(1,X)Y(0)
       \operatorname{jarY}(1,X)Y(0)\\
&\quad-Y(0)\operatorname{jarY}(2,X)Y(0).
\end{aligned}
\tag{4}
\]

The order of all matrix factors is retained. The coefficient `2` is the
sum of the two mixed product derivatives. Applying (1), (3), and the
matrix norm inequality gives the three separate inequalities

\[
\begin{aligned}
\operatorname{vflux}(Y(0))&\leq\frac C a,\\
r\,\operatorname{vflux}(\operatorname{jarY}(1,Y))
&\leq\frac C a\,(Aa)\,\frac C a
=\frac{AC^2}{a},\\
r^2\operatorname{vflux}(\operatorname{jarY}(2,Y))
&\leq
2\frac C a\,(Aa)\,\frac C a\,(Aa)\,\frac C a
+\frac C a\,(Aa)\,\frac C a\\
&=\frac{2A^2C^3+C^2A}{a}.
\end{aligned}
\tag{5}
\]

The source's exact common cost is

\[
\begin{aligned}
\operatorname{inverseBill}(A,C)
&=(C+AC^2)+(2A^2C^3+C^2A),\\
\operatorname{Jam}\bigl(r,Y,\operatorname{inverseBill}(A,C)/a\bigr).
\end{aligned}
\tag{6}
\]

The hypotheses imply `A,C ≥ 0`. Consequently each numerator in (5)
is bounded by the sum in (6).

For a uniform family, `Fiesta.inv` applies (6) with the source's
`a = T i`. A common inverse bound `B/(T i)` yields the common witness
`inverseBill A B`, before any choice of `i`. This is the actual
source proof; it does not invoke an unquantified inverse-continuity
argument to obtain the uniform cost. [Complete inverse proof][weights]

## 3. Product differences and the power of the inverse error

Here `U,T` are the matrix-valued functions in the source's local product
lemma; this local `T` is distinct from the later real scale family.
The raw derivatives of the full product are

\[
\begin{aligned}
\operatorname{jarY}(0,U T)&=U(0)T(0),\\
\operatorname{jarY}(1,U T)
&=U(0)\operatorname{jarY}(1,T)
  +\operatorname{jarY}(1,U)T(0),\\
\operatorname{jarY}(2,U T)
&=U(0)\operatorname{jarY}(2,T)
 +2\operatorname{jarY}(1,U)\operatorname{jarY}(1,T)
 +\operatorname{jarY}(2,U)T(0).
\end{aligned}
\tag{7}
\]

For `Jam r U A` and `Jam r T C` with `r ≥ 0`, the bounds for orders
zero, one and two are respectively `AC`, `2AC` and `4AC`. Hence
`Jam.sweet` uses exactly `4AC`. The family rule `Fiesta.pair` has
uniform witness `4AB` when its two source witnesses are `A,B`.

The exact difference identity used by `Fiesta.pairDif` is

\[
U(i,t)W(i,t)-V(i,t)J(i,t)
=U(i,t)(W(i,t)-J(i,t))
 +(U(i,t)-V(i,t))J(i,t).
\tag{8}
\]

It converts the source contracts with weights `L`, `M`, `T*L` and
`T*M` into the product-difference weight `T*(L*M)`.

For the inverse rule `Fiesta.invDiff`, the two complete matrices obey

\[
(X(i,t))^{-1}-(Y(i,t))^{-1}
=-(X(i,t))^{-1}(X(i,t)-Y(i,t))(Y(i,t))^{-1}
\tag{9}
\]

on a neighborhood of zero where both determinants are nonzero.
With the source's weights, the exact cancellation is

\[
T(i)^{-1}\,(L(i)T(i))\,T(i)^{-1}
=L(i)T(i)^{-1}.
\tag{10}
\]

This rule requires the stated uniform inverse bounds for both matrices,
analyticity of both, and their nonzero determinants at zero. It does
not require the matrix difference to be small enough for a geometric
series. The weights in (10) follow from the complete resolvent identity.
[Product and difference proofs][weights]

## 4. The regulator controls the full physical matrices

The source's `flay k` is the Euclidean norm of the real loop momentum
`k : Track`. Its lattice momentum norm is `shadeK (axes k)`.
`pebWeight p μ = shadeK p^2 + μ^2`. On the real fundamental cube,
`orbit_lower` supplies

\[
\frac14\,\operatorname{flay}(k)
\leq\operatorname{shadeK}(\operatorname{axes}k).
\tag{11}
\]

`ColdR X T μ r` includes, for every `i`,

\[
\begin{gathered}
0<T(i)\leq r,\qquad
\operatorname{flay}(X.\mathrm{lens}(i))\leq T(i)
\leq\operatorname{flay}(X.\mathrm{lens}(i))+\mu(i),\\
0<\mu(i)\leq T(i),\qquad \mu(i)\leq1,\qquad
\|X.\mathrm{boost}(i)\|\leq1,
\end{gathered}
\tag{12}
\]

and membership of `axes (X.lens i)` in the real fundamental cube.
The norm on `boost` is the source's norm on `Track`.
For these exact hypotheses,

\[
\begin{aligned}
T(i)^2
&\leq\bigl(\operatorname{flay}(X.\mathrm{lens}(i))+\mu(i)\bigr)^2\\
&\leq2\operatorname{flay}(X.\mathrm{lens}(i))^2+2\mu(i)^2\\
&\leq32\operatorname{shadeK}(\operatorname{axes}(X.\mathrm{lens}(i)))^2
      +2\mu(i)^2\\
&\leq64\operatorname{pebWeight}
  (\operatorname{axes}(X.\mathrm{lens}(i)),\mu(i)).
\end{aligned}
\tag{13}
\]

Thus the source's `cold_safe` constant is exactly `1/64`.

### 4.1 The ninth power in the full regulator

For a real momentum `p`, the exact scalar regulator is

\[
\begin{aligned}
\operatorname{satin}(\mu,p)
&=\mu^2
\left(\frac{\mu^2}{\operatorname{shadeK}(p)^2+\mu^2}\right)^9,\\
\operatorname{throne}(\mu,p)
&=\operatorname{shadeK}(p)^2
 +\mu^2
\left(\frac{\mu^2}{\operatorname{shadeK}(p)^2+\mu^2}\right)^9.
\end{aligned}
\tag{14}
\]

These real nonnegative values are understood in the complex scalar
matrices of the source. `terrain_min` proves the following for its
local real variable `x ≥ 0` and `μ > 0`.

If `x < μ²`, then

\[
\frac{\mu^2}{x+\mu^2}\geq\frac12,\qquad
\mu^2\left(\frac{\mu^2}{x+\mu^2}\right)^9
\geq\frac{\mu^2}{512}
\geq\frac{x+\mu^2}{1024}.
\]

If `μ² ≤ x`, then

\[
x+\mu^2\left(\frac{\mu^2}{x+\mu^2}\right)^9
\geq x\geq\frac{x+\mu^2}{2}
\geq\frac{x+\mu^2}{1024}.
\]

In both cases, with `x = shadeK p²`,

\[
\operatorname{throne}(\mu,p)
\geq\frac1{1024}\operatorname{pebWeight}(p,\mu).
\tag{15}
\]

At zero lattice momentum the regulator in (14) is exactly `μ²`.
The full matrix is therefore controlled there as well.
[Scalar regulator and exact lower bound][realgap]

### 4.2 The vector lower bound uses the full differential identity

The source's complete matrix is

\[
\operatorname{dais}(G,\mu,K,p)
=\operatorname{rug}(G,K,p)
+\operatorname{pageD}(G,0,p)
 \operatorname{pageD}(G,0,-p)^{\mathsf T}
+\operatorname{satin}(\mu,p)\,1.
\tag{16}
\]

Here `K : Bed` is the actual metric bed and `x : Phase (Loc G 1)`
is an arbitrary full complex one-form. For real `p`,
`pure_grade` is the complete norm identity. The adjoint symbol
`\dagger` denotes the source's conjugate transpose `ᴴ`, and `slug`
is its Euclidean vector norm:

\[
\begin{aligned}
&\operatorname{slug}\!\left(
  \operatorname{pageD}(G,0,p)^\dagger x\right)^2
+\operatorname{slug}\!\left(\operatorname{pageD}(G,1,p)x\right)^2\\
&\hspace{25mm}
=\operatorname{shadeK}(p)^2\,\operatorname{slug}(x)^2.
\end{aligned}
\tag{17}
\]

The hypotheses
`K.metric.strip σ A`, `σ > 0` and
`∀ n, Floor K w n ε Z` supply `rug_test`:

\[
\varepsilon\,
\operatorname{slug}(\operatorname{pageD}(G,1,p)x)^2
\leq
\operatorname{Re}\operatorname{dotProduct}
\bigl(\operatorname{star}x,\operatorname{rug}(G,K,p)x\bigr).
\tag{18}
\]

For `ε > 0`, the local `n` in `dais_floor` is the real scalar
`μ²(μ²/(shadeK p²+μ²))⁹`. Its local `k` is `min ε 1`.
Using (15), (17), and (18), with their original names explained here,

\[
\begin{aligned}
&\frac{\min(\varepsilon,1)}{1024}
 \operatorname{pebWeight}(p,\mu)\operatorname{slug}(x)^2\\
&\leq
\min(\varepsilon,1)\bigl(\operatorname{shadeK}(p)^2+n\bigr)
\operatorname{slug}(x)^2\\
&=\min(\varepsilon,1)
\left[
\operatorname{slug}(\operatorname{pageD}(G,0,p)^\dagger x)^2
+\operatorname{slug}(\operatorname{pageD}(G,1,p)x)^2
+n\operatorname{slug}(x)^2
\right]\\
&\leq
\operatorname{slug}(\operatorname{pageD}(G,0,p)^\dagger x)^2
+\varepsilon\operatorname{slug}(\operatorname{pageD}(G,1,p)x)^2
+n\operatorname{slug}(x)^2\\
&\leq
\operatorname{Re}\operatorname{dotProduct}
\bigl(\operatorname{star}x,\operatorname{dais}(G,\mu,K,p)x\bigr).
\end{aligned}
\tag{19}
\]

Every term belongs to the same arbitrary full vector `x`.
The metric lower bound is required at every finite side `n` before it
is transferred to every real momentum in `rug_test`. This all-period
input must not be replaced by one convenient period.

`Stable U a` means `a*slug x ≤ slug (U*x)` for every vector `x`.
Cauchy–Schwarz converts (19) to this inequality. `Stable.safe` proves
invertibility by injectivity; `Stable.bill` then applies the same
inequality to `U⁻¹*x` and obtains `vflux U⁻¹ ≤ a⁻¹`.

Combining (13), (15), and (19), the actual zero-external-momentum
inverse bounds furnished to `Tall` are

\[
\begin{aligned}
&\operatorname{vflux}
\left[
\operatorname{storm}
\left(X,i\mapsto\operatorname{cinder}(G,\mu(i)),i,0\right)^{-1}
\right]
\leq\frac{64}{T(i)^2},\\
&\operatorname{vflux}
\left[
\operatorname{storm}
\left(X,i\mapsto\operatorname{coring}(G,\mu(i)),i,0\right)^{-1}
\right]
\leq\frac{65536}{T(i)^2},\\
&\operatorname{vflux}
\left[
\operatorname{storm}
\left(X,i\mapsto\operatorname{massif}(G,\mu(i),F(i)),i,0\right)^{-1}
\right]
\leq\frac{65536}{\min(\varepsilon,1)\,T(i)^2}.
\end{aligned}
\tag{20}
\]

These are the explicit witnesses selected by `cinderTall`, `grainTall`
and `granaryTall` through `solidT`. The vector case requires the same
`ε > 0` throughout the family of `HouseWord` inputs.
The constants in (20) do not depend on `μ(i)`.
[Full vector lower bound][aux] · [Differential and metric identities][static]
· [Stable inverse proof][slabs] · [Actual family suppliers][propagators]

## 5. Why the symbol errors have the stated powers

`Floe X F W r` retains the complete matrix family `F` and the complete
continuum first vertex `W`. It supplies uniform analytic derivative
bounds on the real ball of radius `r`, with the following vanishing
orders at zero: the difference of the unregulated matrix symbol and
`skull` has order `3`; the difference of the first vertex and `W` has
order `2`. The source expresses these orders by `Rays`.

For an analytic function, `rays_jet` identifies these orders with the
vanishing of every lower derivative at zero. The exact real estimate
`dawn` is

\[
\|\operatorname{iteratedFDeriv}_{\mathbb R}(n,f,b)\|
\leq A\|b\|^{u-n}
\qquad(0\leq n\leq u),
\tag{21}
\]

provided all derivatives below `u` vanish at zero and the `u`th
derivative is bounded by `A` throughout the closed ball containing
the segment from zero to `b`. Its source proof descends through the
derivative orders, using the mean-value inequality on that convex ball.

For the source's line `a(i)+t*b(i)`,
`‖a(i)‖ ≤ T(i)` and `‖b(i)‖ ≤ 1`, multiplying (21) by `T(i)^n`
gives

\[
\begin{aligned}
T(i)^n
\left\|
\left.\frac{d^n}{dt^n}f(a(i)+t\,b(i))\right|_{t=0}
\right\|
&\leq A T(i)^n T(i)^{u-n}\\
&=A T(i)^u
\qquad(n\leq2,\ 2\leq u).
\end{aligned}
\tag{22}
\]

This is the scale calculation inside `sipPatrol`. Its matrix conversion
uses the exact source factor
`fest α β = (Fintype.card α)*(Fintype.card β)`.
`sipLight` covers degree one with the additional common factor
`(1+C)^2` when `T i ≤ C`, including derivative order two.
These are finite fixed matrix-size factors, independent of the family
member and regulator.

The resulting full matrix contracts are

| Source proof | Exact `Fiesta` weight, with derivative scale `T` |
|---|---|
| `bloomJ`, bare matrix minus `shone` | `T^3` |
| `bloomJ`, continuum matrix `shone` | `T^2` |
| `sepJ`, each bare first vertex minus `panT` or `panL` | `T^2` |
| `sepJ`, each continuum first vertex | `T` |
| `glaze`, complete regulator film | `μ^2` in `Week` |
| `Week.spot` for that regulator | `T⁻¹*μ^2` |
| `Week.pays` for that regulator | `T⁻²*μ^2` |

`Week` includes the actual shifted matrix, both oriented first vertices,
and the second field vertex. The regulator estimate is obtained from
`cinderTall`, `Week.invW`, two successive cubic products, and the final
factor `μ²`: the two cubic products give the ninth power in (14).
No part of the regulator film is omitted when passing to these weights.

The common derivative bounds on the actual jar come from its fixed
complex-strip fees. `circleTax` has the exact recurrence

\[
\operatorname{circleTax}(\sigma,0)=1,\qquad
\operatorname{circleTax}(\sigma,n+1)
=\frac{\operatorname{circleTax}(\sigma,n)}
       {\sigma/2^{n+1}},
\]

so the first required values are

\[
\operatorname{circleTax}(\sigma,1)=\frac2\sigma,\quad
\operatorname{circleTax}(\sigma,2)=\frac8{\sigma^2},\quad
\operatorname{circleTax}(\sigma,3)=\frac{64}{\sigma^3}.
\tag{23}
\]

`patrol_president` chooses the finite sum of the absolute values of
these derivative bounds through the requested order. The fixed jar
width and fee precede the entire family; the varying qualitative width
inside `HouseWord` is not used as a new uniform denominator.
[Derivative induction, strip bounds and matrix conversion][weights]
· [Actual symbol and regulator lifts][propagators]
· [Strip differentiation cost][oracle]

## 6. Complete resolvent comparison and all four bubble factors

Now assume the actual `Fleet X T μ F G W r` and
`T = flay ∘ X.lens`. `Fleet` consists of the preceding `Floe`,
`Week X T (μ^2) G`, `Tall X (T^2) (atopY F G)`, and `ColdR`.
The local matrix family in `cool0` is `Z = atopY F G`.
Its shift hypotheses are `‖e i‖ ≤ 1` and
`e i = 0 ∨ e i = X.boost i` for every `i`; it also takes the
regulator derivative contract `fibP X T (μ^2) G e`.
The `Week` input supplies this contract for each of the two actual
callers below. Under these hypotheses, the complete symbol difference has weight

\[
T(i)^3+\mu(i)^2
=\left(T(i)+\frac{\mu(i)^2}{T(i)^2}\right)T(i)^2
=\operatorname{rimEdge}(T,\mu,i)\,T(i)^2.
\tag{24}
\]

This explains the actual definition
`rimEdge T μ = T + μ^2*(T^2)⁻¹`.
The continuum matrix at external parameter zero is
`skull (X.lens i) α = pebb (X.lens i) • 1`, with
`pebb (X.lens i) = (T i)^2`. `skullSafe` gives its inverse bound
with constant `1`. The physical inverse uses (20).
Equations (6), (9) and (24) therefore give

\[
\begin{aligned}
&\operatorname{Fiesta}\left(
T,(T^2)^{-1},
(i,t)\mapsto\operatorname{boomY}(X,Z,e,i,t)^{-1}
\right),\\
&\operatorname{Fiesta}\left(
T,(T^2)^{-1},
(i,t)\mapsto\operatorname{shone}(\alpha,X,e,i,t)^{-1}
\right),\\
&\operatorname{Fiesta}\left(
T,\operatorname{rimEdge}(T,\mu)(T^2)^{-1},
(i,t)\mapsto
\operatorname{boomY}(X,Z,e,i,t)^{-1}
-\operatorname{shone}(\alpha,X,e,i,t)^{-1}
\right).
\end{aligned}
\tag{25}
\]

These are `cool0`. Its actual callers in `brass` take `e = 0` and
`e = X.boost`.

For the first-vertex difference, the two weights combine by the exact
inequalities

\[
\begin{aligned}
T(i)^2
&\leq\operatorname{rimEdge}(T,\mu,i)T(i)
=T(i)^2+\frac{\mu(i)^2}{T(i)},\\
\frac{\mu(i)^2}{T(i)}
&\leq\operatorname{rimEdge}(T,\mu,i)T(i).
\end{aligned}
\tag{26}
\]

The source's `brass` uses `K i t = carre X Z i t` and
`D i t = (shone α X 0 i t)⁻¹`. Its physical bubble is

\[
\begin{aligned}
\operatorname{lowerJet}(X,Z,i,t)
={}&K(i,t)\operatorname{boltB}(X,Z,X.\mathrm{boost},i,t)\\
&\cdot\operatorname{coup}(X,Z,i,t)
\operatorname{boltA}(X,Z,X.\mathrm{boost},i,t).
\end{aligned}
\]

The continuum bubble is

\[
\begin{aligned}
\operatorname{haloC}(X,W,i,t)
={}&D(i,t)\operatorname{panL}(X,W,X.\mathrm{boost},i,t)\\
&\cdot\operatorname{shone}
(\alpha,X,X.\mathrm{boost},i,t)^{-1}
\operatorname{panT}(X,W,X.\mathrm{boost},i,t).
\end{aligned}
\]

The repeated identity (8) gives all four differences explicitly:

\[
\begin{aligned}
&\operatorname{lowerJet}(X,Z,i,t)-\operatorname{haloC}(X,W,i,t)\\
={}&K(i,t)\operatorname{boltB}(X,Z,X.\mathrm{boost},i,t)
\operatorname{coup}(X,Z,i,t)\\
&\quad\cdot\bigl[
\operatorname{boltA}(X,Z,X.\mathrm{boost},i,t)
-\operatorname{panT}(X,W,X.\mathrm{boost},i,t)\bigr]\\
&+K(i,t)\operatorname{boltB}(X,Z,X.\mathrm{boost},i,t)
\bigl[\operatorname{coup}(X,Z,i,t)
-\operatorname{shone}(\alpha,X,X.\mathrm{boost},i,t)^{-1}\bigr]
\operatorname{panT}(X,W,X.\mathrm{boost},i,t)\\
&+K(i,t)
\bigl[\operatorname{boltB}(X,Z,X.\mathrm{boost},i,t)
-\operatorname{panL}(X,W,X.\mathrm{boost},i,t)\bigr]
\operatorname{shone}(\alpha,X,X.\mathrm{boost},i,t)^{-1}
\operatorname{panT}(X,W,X.\mathrm{boost},i,t)\\
&+\bigl[K(i,t)-D(i,t)\bigr]
\operatorname{panL}(X,W,X.\mathrm{boost},i,t)
\operatorname{shone}(\alpha,X,X.\mathrm{boost},i,t)^{-1}
\operatorname{panT}(X,W,X.\mathrm{boost},i,t).
\end{aligned}
\tag{27}
\]

The ordinary inverse and first-vertex weights are `T⁻²` and `T`.
The difference weights in (25) and (26) insert one factor `rimEdge`.
For every term of (27), multiplication of all four weights gives

\[
\operatorname{rimEdge}(T,\mu,i)\,
T(i)^{-2}T(i)T(i)^{-2}T(i)
=\frac{\operatorname{rimEdge}(T,\mu,i)}{T(i)^2}.
\tag{28}
\]

All derivative costs are paid by the explicit `Jam.sweet` and
`Fiesta.pairDif` rules. This proves the actual `brass` contract
for the whole matrix difference.

`focus_bill` converts a `Fiesta T L` matrix bound with witness `A`
into

\[
\left|
\operatorname{flareY}\!\left(
2,t\mapsto\operatorname{tr}(F(i,t))\right)
\right|
\leq
(\operatorname{Fintype.card}\beta)\,
\frac{A L(i)}{T(i)^2}.
\tag{29}
\]

With (28), the source's resulting witness is called `A` in
`haloControl`, and the exact final error is

\[
\begin{aligned}
&\left|
\operatorname{flareY}\!\left(
2,t\mapsto\operatorname{tr}(\operatorname{lowerJet}(X,Z,i,t))\right)
-\operatorname{flareY}\!\left(
2,t\mapsto\operatorname{tr}(\operatorname{haloC}(X,W,i,t))\right)
\right|\\
&\leq\frac{A\operatorname{rimEdge}(T,\mu,i)}{T(i)^4}
=\frac A{T(i)^3}+\frac{A\mu(i)^2}{T(i)^6}.
\end{aligned}
\tag{30}
\]

The two powers required for the integrable remainder have now been
derived from the complete inverse identity, all four matrix factors,
and the raw second derivative. [Actual comparison proof][propagators]

## 7. The second field vertex is included, with its different bound

`upperJet X Z` is the full tadpole matrix
`carre X Z * oozeY X Z`. `tadControl` separates the two actual summands
of `Z = atopY F Y`:

\[
\operatorname{upperJet}(X,Z,i,t)
=\operatorname{carre}(X,Z,i,t)\operatorname{oozeY}(X,F,i,t)
+\operatorname{carre}(X,Z,i,t)\operatorname{oozeY}(X,Y,i,t).
\tag{31}
\]

The unshifted `carre` is independent of `t`. The bare second field
vertex has two unweighted external-momentum derivatives bounded by
`rainP`. Consequently its contribution to the trace derivative has
weight `T(i)⁻²`.

The regulator second field vertex has weight `μ(i)^2/T(i)^2`,
and its inverse has weight `T(i)⁻²`. The raw second derivative
adds another `T(i)⁻²` through (29). Thus `tadControl` proves

\[
\exists A,B\geq0,\quad\forall i,\qquad
\left|
\operatorname{flareY}\!\left(
2,t\mapsto\operatorname{tr}(\operatorname{upperJet}(X,Z,i,t))
\right)\right|
\leq\frac A{T(i)^2}+\frac{B\mu(i)^2}{T(i)^6}.
\tag{32}
\]

This first term is less singular than the bubble error. The source
does not set it to zero.

In `Rally.shell`, `A,B` are the vector and ghost bubble-error witnesses;
`u,v` and `x,y` are their respective two tadpole witnesses from (32).
All are nonnegative. Its local `a = T i` and `w = μ i` satisfy
`0 < a ≤ r`. Retaining the determinant signs and both factors of one
half, and using their absolute values at most one, gives the source
bound

\[
\begin{aligned}
&\left(\frac u{a^2}+\frac{vw^2}{a^6}\right)
+\left(\frac x{a^2}+\frac{yw^2}{a^6}\right)\\
&\quad+\frac{B(a+w^2/a^2)}{a^4}
+\frac{A(a+w^2/a^2)}{a^4}\\
&=\frac{ua+xa+A+B}{a^3}
+\frac{(A+B+v+y)w^2}{a^6}\\
&\leq\frac{\max(ur+xr+A+B,A+B+v+y)}{a^3}\\
&\quad+
\frac{\max(ur+xr+A+B,A+B+v+y)w^2}{a^6}.
\end{aligned}
\tag{33}
\]

Thus the exact source witness is
`P = max (u*r + x*r + A + B) (A + B + v + y)`.
Its conclusion concerns the full `keelRay` of `amena`, with the
continuum `poleVec` subtracted. Both tadpoles and both bubble errors
have been paid. [Complete combination proof][bubbles]

## 8. Why the constants precede the block factor

The preceding estimates hold for arbitrary index type `ι`. The source
uses that freedom in `astronomy` to include every admissible physical
input at once, before choosing any single regulator value.

With `V.fees η C`, `V.grey`, `η > 0`, `ε > 0`, and `G.Simple`
fixed, its exact quantifier order is

\[
\begin{aligned}
\forall D,A\in\mathbb R,\quad
\exists i,j\geq0,\quad
\forall p:\operatorname{Orion}(V,\eta,D,\varepsilon,A),\qquad\\
\operatorname{Waves1}\!\left(
i,p.\mu,
\operatorname{keelRay}\!\left(
\operatorname{amena}\!\left(p.\mu,G,
(p.l.\operatorname{combine}V).\operatorname{cast}\right),p.a
\right)\right)
\quad\wedge\\
\operatorname{Waves2}\!\left(
j,p.\mu,
\operatorname{keelRay}\!\left(
\operatorname{amena}\!\left(p.\mu,G,
(p.l.\operatorname{combine}V).\operatorname{cast}\right),p.a
\right),G\right).
\end{aligned}
\tag{34}
\]

The source names `i,j` in this theorem are the two real constants.
Each `Orion` contains the actual bed, clip, jar, regulator, color label,
`HouseWord`, fixed-width fee bound, and `soft 3` hypothesis.

For `Waves1`, the index family is the entire `Hstar`:
every such `Orion` together with every momentum in the real
fundamental cube. `Looms` chooses
`T = flay ∘ X.lens + μ` and the fixed bound
`furthest = 1 + 2*π`. Hence the estimate includes zero momentum.

For `Waves2`, the source uses the subfamily with
`μ ≤ flay (X.lens i)` and takes `T = flay ∘ X.lens`.
This positive annular scale authorizes the continuum inverse in (25).
The same fixed `furthest` bounds it. `Rally.shell` then provides one
constant for that whole subfamily.

In the actual construction `μ = inch L = 1/(L.val)` is selected only
after these family constants exist. This is the point at which the
uniformity required by `absoluteGeode` is supplied. The quantitative
proof uses the fixed strip fees and positive floor constant; it never
substitutes a shrinking qualitative `HouseWord` strip width into the
uniform costs. [Universal family construction][bubbles]

## Source status and next analytic boundary

The complete bodies of the weighted product/inverse calculus,
`terrain_min`, `dais_floor`, `Stable.bill`, `cold_safe`, the three
`Tall` producers, `dawn`, `sipPatrol`, `sipLight`, `bloomJ`, `sepJ`,
`glaze`, `cool0`, `brass`, `tadControl`, `haloControl`,
`Rally.shell`, and `astronomy` were read for this note.
Equations (4)–(6), (13)–(20), and (24)–(33) were explicitly rederived.

`rug_test`, `pure_grade` and `range_field` were also inspected.
Their full-field conclusions and all-period hypotheses are retained.
The bodies of `bedLum` and `inflamed` were read to confirm how their
physical matching inputs enter `Floe`. Their upstream Taylor matching,
including `bed_gain` and `vectorPing`, is not rederived here.
The construction of the universal `Floor` input and the transitive
production of every jar fee remain upstream producer work. The complete
Ward/symmetry identification is not discharged by this calculation.

The accompanying registry records exact declaration tokens, source lines,
whole-file hashes and referential edges. The checker performs no
elaboration, kernel checking or semantic dependency verification.
Its recorded run passes 14 files, 228 exact declaration tokens,
14 original-archive byte matches and 133 referential supplier edges;
`lean_run` and `proof_verified` are both `false`.
The official full replay has its own independent status.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[matrix]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/UniformMatrix.lean
[weights]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Weights.lean
[propagators]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Propagators.lean
[realgap]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/RealGap.lean
[aux]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/AuxReferences.lean
[static]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Block/Static.lean
[slabs]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/Slabs.lean
[oracle]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Shape/LocalOracle.lean
[bubbles]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean
