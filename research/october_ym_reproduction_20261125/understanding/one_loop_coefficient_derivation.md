# Exact determinant and momentum integral for the one-loop coefficient

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, root. Date: 25 November 2026.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.
Submission: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`,
as included in `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.

This calculation follows the active `YM.Next.STATIONARY.OneLoop` proofs.
It derives the complete determinant variation, the vector/ghost signs and
Taylor factors, the angular coefficient, the normalized logarithmic integral,
and the uniform whole-domain error conditional on the exact `Waves1` and
`Waves2` estimates. The physical production of those estimates and the Ward
argument identifying the entire quadratic form are separate supplier proofs.
They cannot be replaced by this calculation of a scalar coefficient.

All named functions below use the source's identifiers. Their meanings are
given where they enter. No field directions or color factors are removed.

## 1. Differentiate the full finite determinant

In `Joint/OnShell.lean`, `P` is a real finite square-matrix-valued function
on the real normed field space. `Memo P x` states the required real-analytic
regularity near the field `x`; in finite dimensions it permits the ordinary
matrix differentiation rules. The source's `directionM P x u` is its first
derivative in the full field direction `u`, and `bendM P x u v` is its mixed
second derivative in `u,v`. Assume `det(P x) ≠ 0`.

Jacobi's formula follows from the exact determinant identity

\[
\det(A+tM)=\det(A)\det(1+tA^{-1}M),
\]

with the source's arbitrary matrices `A,M` and `det A ≠ 0`:

\[
\left.\frac{d}{dt}\det(A+tM)\right|_{t=0}
=\det(A)\operatorname{tr}(A^{-1}M).
\]

Differentiate the complete inverse identity, then multiply on the right by
`(P x)⁻¹`:

\[
\begin{aligned}
0
&=\operatorname{directionM}(P^{-1},x,u)P(x)
  +P(x)^{-1}\operatorname{directionM}(P,x,u),\\
\operatorname{directionM}(P^{-1},x,u)
&=-P(x)^{-1}\operatorname{directionM}(P,x,u)P(x)^{-1}.
\end{aligned}
\]

Here `D_u` means differentiation in the full field direction `u`. The first
derivative of the logarithm is therefore

\[
\begin{aligned}
\mathrm{D}_u\log\det P(x)
&=\frac{\det P(x)\,
\operatorname{tr}\!\left(P(x)^{-1}
\operatorname{directionM}(P,x,u)\right)}{\det P(x)}\\
&=\operatorname{tr}\!\left(P(x)^{-1}
\operatorname{directionM}(P,x,u)\right).
\end{aligned}
\]

The second derivative is an actual mixed derivative, with no Taylor
factorial included. Applying the product
rule and the inverse formula gives

\[
\boxed{
\begin{aligned}
\mathrm{D}_u\mathrm{D}_v\log\det P(x)
&=\operatorname{tr}\!\left(
P(x)^{-1}\operatorname{bendM}(P,x,u,v)\right)\\
&\quad-\operatorname{tr}\!\left(
P(x)^{-1}\operatorname{directionM}(P,x,u)
P(x)^{-1}\operatorname{directionM}(P,x,v)\right).
\end{aligned}}
\]

This is `Stationary.trace_log`. Its mathematical hypothesis here is a
nonzero real determinant; the physical positive-Hessian hypotheses are
supplied by the clients. The formula does not assert a uniform spectral
bound. [Complete determinant proof][onshell] · [Analytic contract][completion]

## 2. Keep the two different factors of one half

In the source's `Film`, `tab` is the unperturbed matrix, `coupon` its inverse,
`spot` the first field derivative, and `arch` the mixed second field
derivative with its actual momenta. `Film.framePay` is exactly the matrix
whose trace is the preceding two-term expression, with the two external
momenta retained. `Film.figure` is its full trace at external momenta
`-p,p`. [Full matrix expression][fourier]

In `OneLoop/Lattice.lean`, `massif G μ F` is the complete regulated vector
matrix family and `coring G μ` the complete regulated ghost family. The
source's integrand is

\[
\operatorname{amena}(\mu,G,F)
=\frac12\operatorname{figure}(\operatorname{massif}(G,\mu,F))
-\operatorname{figure}(\operatorname{coring}(G,\mu)).
\]

The first `1/2` is the vector log-determinant coefficient. The ghost
coefficient is `-1`. Both families include the actual regulator terms;
`massif` and `coring` are not replaced by their limiting symbols in this
identity. [Exact definitions][lattice]

The source defines `flareY n f` to be the raw `n`th derivative of the
one-variable function `f` at zero, evaluated on unit directions. Thus

\[
\operatorname{flareY}(2,f)=f''(0).
\]

The function `strolls` divides that momentum derivative by `2`:

\[
\operatorname{strolls}(f,k)
=\frac12\left.\frac{d^2}{dt^2}
f\!\left(\operatorname{axes}(t\,\operatorname{step}(0)),
          \operatorname{axes}(k)\right)\right|_{t=0}.
\]

`axes` converts the real angular variables to the complex momentum
variables of the source, and `step 0` is its first unit direction.
`keelRay F b` applies `strolls` to the two identical field slots
`(coord 1,b)` of the complete integrand `F`. Here `b` is a unit color
direction in the source normalization, and `coord 1` is the second
spacetime direction. These directions are orthogonal. Consequently the
literal `Rally.coin` identity has both factors:

\[
\operatorname{keelRay}
\bigl(\operatorname{Rally.bait}(G,F,\mu,i),b(i),X.\mathrm{lens}(i)\bigr)
=\frac12\left[
\frac12\operatorname{flareY}\!\left(2,\operatorname{rod}\!\left(X,j\mapsto\operatorname{massif}(G,\mu(j),F(j)),i\right)\right)
-\operatorname{flareY}\!\left(2,\operatorname{rod}\!\left(X,j\mapsto\operatorname{coring}(G,\mu(j)),i\right)\right)
\right].
\]

In this source statement, `X` is the declared `Burst` of momenta and
external directions, and `rod` evaluates the complete matrix `figure`
along that burst. The outer `1/2` is the momentum Taylor factorial.
It is distinct from the inner vector determinant factor.
[Raw derivatives][weights] · [Rally.coin and the coefficient][bubbles]

## 3. Evaluate the full color and vector traces

For a simple gauge group `G`, `pearl b` is a unit vector of the physical
color inner product and `tintX b` is the complexified matrix of its adjoint
action on the entire color space. The source's invariant trace theorem gives

\[
\langle\operatorname{pearl}(b),\operatorname{pearl}(b)\rangle=1,
\qquad
\operatorname{tr}\!\left(\operatorname{tintX}(b)^2\right)
=-G.\mathrm{casimir}.
\]

This is `taxPerl` followed by `tintTrace`. The full adjoint trace is
retained. [Color matrix][vertices] · [Casimir contraction][bubbles]

The invariant-color assertion itself has a short exact proof. In the local
notation of `Gauge.invariant_scalar`, `B` is any real symmetric bilinear
form on the full color space satisfying

\[
B(G.\mathrm{ad}(x)y,z)=-B(y,G.\mathrm{ad}(x)z).
\]

The source's `A` is its Riesz representative, defined by
`⟨A x,y⟩ = B(x,y)`. Symmetry of `B` makes `A` self-adjoint. The physical
color metric is invariant, so the exact chain is

\[
\begin{aligned}
\langle A(G.\mathrm{ad}(x)y),z\rangle
&=B(G.\mathrm{ad}(x)y,z)\\
&=-B(y,G.\mathrm{ad}(x)z)\\
&=-\langle Ay,G.\mathrm{ad}(x)z\rangle\\
&=\langle G.\mathrm{ad}(x)(Ay),z\rangle.
\end{aligned}
\]

Nondegeneracy of the inner product gives the complete operator identity

\[
A\,G.\mathrm{ad}(x)=G.\mathrm{ad}(x)A.
\]

The finite-dimensional real self-adjoint operator `A` has a real eigenvalue,
called `c` in the source, and a nonzero eigenvector. Its entire eigenspace
is an ideal: if `(A-c1)y=0`, then

\[
\begin{aligned}
(A-c1)G.\mathrm{ad}(x)y
&=G.\mathrm{ad}(x)(Ay)-cG.\mathrm{ad}(x)y\\
&=G.\mathrm{ad}(x)(cy)-cG.\mathrm{ad}(x)y=0.
\end{aligned}
\]

Here `1` is the identity on the full color space. Real simplicity states
that an ideal is zero or the whole space. This eigenspace contains a
nonzero vector, so it is the whole space. Therefore

\[
A=c1,\qquad B(x,y)=c\langle x,y\rangle
\quad\hbox{for every }x,y.
\]

In particular, a vanishing value on one unit vector forces `c=0` and
then forces the entire bilinear form to vanish. This is the exact
nondegeneracy step used by `iris_detect` in the Ward proof; the sampled
zero is used only after symmetry and invariance have been established.

For the source's `minusKilling`,

\[
G.\mathrm{minusKilling}(x,y)
=-\operatorname{tr}\!\left(G.\mathrm{ad}(x)G.\mathrm{ad}(y)\right).
\]

Cyclicity of the trace and the Jacobi identity give its symmetry and
invariance. Applying the preceding result and the source's definition of
`casimir` as the negative averaged adjoint-square trace gives

\[
G.\mathrm{casimir}
=\frac{G.\mathrm{lieDim}\,c}{G.\mathrm{lieDim}}=c,
\qquad
-\operatorname{tr}\!\left(G.\mathrm{ad}(x)G.\mathrm{ad}(y)\right)
=G.\mathrm{casimir}\langle x,y\rangle.
\]

The denominator is nonzero because a simple gauge Lie algebra is
nonabelian and hence its color space is nontrivial. The ordinary
finite-dimensional spectral theorem is used to obtain one eigenvalue;
no eigenspace decomposition or restriction of the physical fields is
used. [Real simplicity and invariant bilinear-form proof][casimir]

For real loop momentum `k`, `flay k` is its Euclidean norm and `pebb k`
is the complex-valued squared norm. They obey

\[
\operatorname{pebb}(k)=\operatorname{flay}(k)^2.
\]

The source's `perL k` is the scalar orbital vertex in the chosen external
field direction. Its `plaid t` is the complete four-dimensional spin
matrix for the external momentum `t step 0`. It has zero trace, acts
through the skew generator of the two indicated orthogonal unit directions,
and is zero on their orthogonal complement. The full four-dimensional
trace, including that complement, gives

\[
\operatorname{tr}(\operatorname{plaid}(t))=0,
\qquad
\operatorname{tr}(\operatorname{plaid}(t)^2)=8t^2,
\]

\[
\begin{aligned}
&\operatorname{tr}\!\left[
\bigl(p\cdot1+\operatorname{plaid}(-t)\bigr)
\bigl(p\cdot1+\operatorname{plaid}(t)\bigr)\right]\\
&=p^2\operatorname{tr}(1)
  -\operatorname{tr}(\operatorname{plaid}(t)^2)
=4p^2-8t^2.
\end{aligned}
\]

Here `p` is the arbitrary complex scalar local to `plaidSurge`, and `1`
is the full vector identity matrix. The color and vector factors obey
the exact tensor-product trace identity `flailTrace`; the ghost analogue
is `shuntTrace`. These yield the source's `waveOrb` and `waveVec`:

\[
\begin{aligned}
\operatorname{tr}(\operatorname{haloC}(S,\operatorname{hurr},i,t))
&=\frac{-G.\mathrm{casimir}\,\operatorname{perL}(k)^2}
{\operatorname{pebb}(k)\operatorname{laxa}(k,t)},\\
\operatorname{tr}(\operatorname{haloC}(S,\operatorname{herr},i,t))
&=\frac{-G.\mathrm{casimir}\,
\bigl(4\operatorname{perL}(k)^2-8t^2\bigr)}
{\operatorname{pebb}(k)\operatorname{laxa}(k,t)}.
\end{aligned}
\]

`haloC` is the complete two-vertex continuum bubble; `hurr` and `herr`
are respectively its ghost and vector vertices. `S` is the burst with
`S.lens i = k`, `S.boost i = step 0` and
`S.mark i = (coord 1,b)`. `laxa k t` is the shifted squared norm.
These equalities hold on an actual neighborhood of `t=0` when
`flay k > 0`; nonvanishing of the shifted denominator follows by
continuity. They are sufficient for the derivatives used below.
[Matrix traces and nonvanishing][bubbles] · [Euclidean norm identity][propagators]

## 4. Compute the second momentum coefficient exactly

The source's `Gaia` is Euclidean four-dimensional space, `exileE` is its
measure-preserving identification with the real angular variable space,
and `springAx 0`, `springAx 1` are the two orthonormal unit vectors used
above. For `x : Gaia`, the identities just used become

\[
\begin{aligned}
\operatorname{pebb}(\operatorname{exileE}x)&=\|x\|^2,\\
\operatorname{perL}(\operatorname{exileE}x)^2
&=-4\langle\operatorname{springAx}(1),x\rangle^2,\\
\operatorname{laxa}(\operatorname{exileE}x,t)
&=\|x\|^2+2t\langle\operatorname{springAx}(0),x\rangle+t^2.
\end{aligned}
\]

The inner products express the source's selected external test without
expanding the vector or color fields. For `x ≠ 0`, direct differentiation gives

\[
\begin{aligned}
\left.\frac{d}{dt}\frac1{\operatorname{laxa}(\operatorname{exileE}x,t)}
\right|_{t=0}
&=-\frac{2\langle\operatorname{springAx}(0),x\rangle}{\|x\|^4},\\
\left.\frac{d^2}{dt^2}\frac1{\operatorname{laxa}(\operatorname{exileE}x,t)}
\right|_{t=0}
&=\frac{8\langle\operatorname{springAx}(0),x\rangle^2}{\|x\|^6}
-\frac2{\|x\|^4}.
\end{aligned}
\]

Take the ghost bubble minus half the vector bubble, with the signs dictated
by the minus-bubble term of the log-determinant formula:

\[
\begin{aligned}
&\operatorname{tr}(\operatorname{haloC}(S,\operatorname{hurr},i,t))
-\frac12\operatorname{tr}(\operatorname{haloC}(S,\operatorname{herr},i,t))\\
&=\frac{G.\mathrm{casimir}
\bigl(\operatorname{perL}(\operatorname{exileE}x)^2-4t^2\bigr)}
{\|x\|^2\operatorname{laxa}(\operatorname{exileE}x,t)}\\
&=-\frac{4G.\mathrm{casimir}
\bigl(\langle\operatorname{springAx}(1),x\rangle^2+t^2\bigr)}
{\|x\|^2\operatorname{laxa}(\operatorname{exileE}x,t)}.
\end{aligned}
\]

Its raw second derivative is

\[
\begin{aligned}
&-\frac{4G.\mathrm{casimir}}{\|x\|^2}
\left[
\langle\operatorname{springAx}(1),x\rangle^2
\left(\frac{8\langle\operatorname{springAx}(0),x\rangle^2}{\|x\|^6}
-\frac2{\|x\|^4}\right)
+\frac2{\|x\|^2}
\right]\\
&=8G.\mathrm{casimir}
\left[
\frac{\langle\operatorname{springAx}(1),x\rangle^2}{\|x\|^6}
-\frac{4\langle\operatorname{springAx}(1),x\rangle^2
\langle\operatorname{springAx}(0),x\rangle^2}{\|x\|^8}
-\frac1{\|x\|^4}
\right].
\end{aligned}
\]

The outer Taylor `1/2` therefore gives exactly the source's `poleVec`:

\[
\boxed{
\begin{aligned}
\operatorname{poleVec}(G,\operatorname{exileE}x)
=4G.\mathrm{casimir}
\left[
\frac{\langle\operatorname{springAx}(1),x\rangle^2}{\|x\|^6}
-\frac{4\langle\operatorname{springAx}(1),x\rangle^2
\langle\operatorname{springAx}(0),x\rangle^2}{\|x\|^8}
-\frac1{\|x\|^4}
\right].
\end{aligned}}
\]

Thus `haloRate` has exactly `2 * poleVec` on its right side before
the Taylor factor is applied. The remaining tadpole and lattice-bubble
differences are retained in `Rally.shell`; they contribute to the explicit
error bound of Section 7. They have not been discarded from `amena`.
[Exact derivative proof and full remainder][bubbles]

## 5. Evaluate both angular moments

For `0 < μ ≤ 1`, the source's shell is

\[
\operatorname{orbShell}(\mu)=\{x:\mathrm{Gaia}\mid\mu<\|x\|\leq1\}.
\]

Its `landX μ` is the integral of `‖x‖⁻⁴` on this shell. The definitions
`joyAx μ u n` and `joyMix μ i j` respectively integrate

\[
\frac{\langle u,x\rangle^n}{\|x\|^{4+n}},
\qquad
\frac{\langle\operatorname{springAx}(i),x\rangle^2
\langle\operatorname{springAx}(j),x\rangle^2}{\|x\|^8}.
\]

The shell and its Euclidean measure are invariant under every orthogonal
change of variables. Hence `joy_rotate` depends on `u` only through its
norm, while homogeneity gives `joy_rate`. Taking the full four-dimensional
trace of the second-moment integral yields

\[
4\operatorname{joyAx}(\mu,\operatorname{springAx}(i),2)
=\operatorname{landX}(\mu),
\qquad
\operatorname{joyAx}(\mu,\operatorname{springAx}(i),2)
=\frac{\operatorname{landX}(\mu)}4.
\]

For distinct `i,j`, the sum and difference of their unit vectors have
squared norm `2`. Rotational invariance and fourth-degree homogeneity give

\[
\begin{aligned}
&\operatorname{joyAx}
(\mu,\operatorname{springAx}(i)+\operatorname{springAx}(j),4)
+\operatorname{joyAx}
(\mu,\operatorname{springAx}(i)-\operatorname{springAx}(j),4)\\
&=8\operatorname{joyAx}(\mu,\operatorname{springAx}(i),4).
\end{aligned}
\]

Expanding only the fourth power of these two scalar inner products gives
the same sum as

\[
4\operatorname{joyAx}(\mu,\operatorname{springAx}(i),4)
+12\operatorname{joyMix}(\mu,i,j).
\]

It follows that

\[
\operatorname{joyAx}(\mu,\operatorname{springAx}(i),4)
=3\operatorname{joyMix}(\mu,i,j).
\]

Taking the trace in the remaining pair of the fourth-moment tensor gives

\[
\begin{aligned}
\operatorname{joyAx}(\mu,\operatorname{springAx}(i),4)
+3\operatorname{joyMix}(\mu,i,j)
&=\operatorname{joyAx}(\mu,\operatorname{springAx}(i),2),\\
6\operatorname{joyMix}(\mu,i,j)
&=\frac{\operatorname{landX}(\mu)}4,\\
\boxed{\operatorname{joyMix}(\mu,i,j)
&=\frac{\operatorname{landX}(\mu)}{24}.}
\end{aligned}
\]

These are `joy_two`, `joy_knot` and `joy_heights`. All integrands are
integrable because the shell is bounded and its radius stays above
the positive number `μ`. [Complete moment proofs][momentum]

## 6. Include the radial measure and torus normalization

The Euclidean four-ball volume is

\[
\operatorname{vol}\overline B(0,r)=\frac{\pi^2}{2}r^4
\qquad(r\geq0).
\]

Consequently the exact radial integration factor is `2π²r³`, and
`polar_m` is

\[
\begin{aligned}
\operatorname{landX}(\mu)
&=2\pi^2\int_\mu^1 r^3r^{-4}\,dr\\
&=2\pi^2\left[\log r\right]_\mu^1
=2\pi^2\log(\mu^{-1}).
\end{aligned}
\]

Insert both angular moments, without changing their measure convention:

\[
\begin{aligned}
\int_{\operatorname{orbShell}(\mu)}
\operatorname{poleVec}(G,\operatorname{exileE}x)\,dx
&=4G.\mathrm{casimir}
\left(\frac14-\frac4{24}-1\right)\operatorname{landX}(\mu)\\
&=4G.\mathrm{casimir}
\left(\frac3{12}-\frac2{12}-\frac{12}{12}\right)
2\pi^2\log(\mu^{-1})\\
&=-\frac{22\pi^2G.\mathrm{casimir}}3\log(\mu^{-1}).
\end{aligned}
\]

The source begins with unit-period normalized Haar measure on its momentum
torus. `guildDraw` converts it to Euclidean measure on
`boundsEarth`, the half-open cube `(-π,π]⁴` under `exileE`. The change of
variables is by `2π` in four dimensions, so the exact source factor is

\[
\operatorname{cartWeight}=(2\pi)^{-4}=\frac1{16\pi^4}.
\]

Therefore `poleSpin` reads

\[
\boxed{
\begin{aligned}
&\operatorname{cartWeight}
\int_{\operatorname{orbShell}(\mu)}
\operatorname{poleVec}(G,\operatorname{exileE}x)\,dx\\
&=\frac1{16\pi^4}
\left(-\frac{22\pi^2G.\mathrm{casimir}}3\right)
\log(\mu^{-1})\\
&=-\frac{11G.\mathrm{casimir}}{24\pi^2}\log(\mu^{-1})
=-G.\mathrm{slopeConstant}\log(\mu^{-1}).
\end{aligned}}
\]

This fixes the sign and every normalization factor. [Haar conversion,
polar measure and poleSpin][momentum] · [Definition of slopeConstant][colors]

## 7. The error is bounded on the entire momentum domain

For the actual full integrand `F : Award G`, the source hypotheses
`Firm σ C (starTrack (F i j))` give an analytic family on the required
complex strips. `starTrack` places both momentum variables in the one
joint strip, and `Firm` supplies holomorphy and the stated uniform bound.
For each fixed positive `μ`, this justifies two external-momentum
derivatives under the integral over the compact cube: the derivatives
are continuous on a compact neighborhood, hence have an integrable
constant majorant. No derivative with respect to `μ` is taken.
`plunge_ride` and `plunge_fare` prove these two interchanges.

The exact coefficient relation `polar_clock` is

\[
\operatorname{alphaPay}(b,\operatorname{profitable}(F))
=\operatorname{cartWeight}
\int_{\operatorname{boundsEarth}}
\operatorname{Re}\bigl(
\operatorname{keelRay}(F,b,\operatorname{exileE}x)\bigr)\,dx.
\]

Here `profitable F` is the source's integrated quadratic symbol;
`alphaPay` extracts its kinetic coefficient with the Taylor normalization
already used above. This identity follows from the actual integral,
not from assigning a continuum coefficient to the lattice symbol.
[Analytic interchange and coefficient identity][momentum]

Use the local source constants `A,D ≥ 0`. Its exact hypotheses are

\[
\begin{aligned}
\operatorname{Waves1}(A,\mu,\operatorname{keelRay}(F,b)):
\quad
\|\operatorname{keelRay}(F,b,\operatorname{exileE}x)\|
&\leq\frac{A}{(\|x\|+\mu)^4},\\
\operatorname{Waves2}(D,\mu,\operatorname{keelRay}(F,b),G):
\quad
\|\operatorname{keelRay}(F,b,\operatorname{exileE}x)
-\operatorname{poleVec}(G,\operatorname{exileE}x)\|
&\leq\frac{D}{\|x\|^3}+\frac{D\mu^2}{\|x\|^6}
\quad(\mu\leq\|x\|).
\end{aligned}
\]

Both apply on the whole real fundamental cube where indicated. They are
the outputs of `astronomy`, built from `Rally.register` and `Rally.shell`;
their physical upstream hypotheses remain essential. [Exact bound contracts][bubbles]

### 7.1 Inner ball

On `‖x‖ ≤ μ`, the first bound is at most `A/μ⁴`. Thus

\[
\begin{aligned}
\left|\int_{\overline B(0,\mu)}
\operatorname{Re}\bigl(\operatorname{keelRay}(F,b,\operatorname{exileE}x)\bigr)\,dx
\right|
&\leq\frac{A}{\mu^4}\operatorname{vol}\overline B(0,\mu)\\
&=\frac{A}{\mu^4}\frac{\pi^2\mu^4}{2}
=\frac{A\pi^2}{2}.
\end{aligned}
\]

### 7.2 Annulus

The two exact radial integrals are

\[
\begin{aligned}
\int_{\operatorname{orbShell}(\mu)}\|x\|^{-3}\,dx
&=2\pi^2\int_\mu^1 1\,dr=2\pi^2(1-\mu),\\
\int_{\operatorname{orbShell}(\mu)}\|x\|^{-6}\,dx
&=2\pi^2\int_\mu^1 r^{-3}\,dr
=\pi^2(\mu^{-2}-1).
\end{aligned}
\]

It follows that

\[
\begin{aligned}
&\left|\int_{\operatorname{orbShell}(\mu)}
\left[\operatorname{Re}\bigl(\operatorname{keelRay}(F,b,\operatorname{exileE}x)\bigr)
-\operatorname{poleVec}(G,\operatorname{exileE}x)\right]dx\right|\\
&\leq2\pi^2D(1-\mu)+\pi^2D(1-\mu^2)
\leq3\pi^2D.
\end{aligned}
\]

### 7.3 The rest of the cube

Outside the unit ball, `‖x‖ > 1`, so the first pointwise bound is at
most `A`. The exact estimate used by the source is

\[
\left|\int_{\operatorname{boundsEarth}\setminus\overline B(0,1)}
\operatorname{Re}\bigl(\operatorname{keelRay}(F,b,\operatorname{exileE}x)\bigr)\,dx
\right|
\leq A\operatorname{vol}(\operatorname{boundsEarth}).
\]

The cube measure is exactly `(2π)⁴ = 16π⁴`: `exileE` preserves volume,
and each of its four intervals has length `2π`. Combining the three
disjoint regions gives the source's `costZone` in fully evaluated form:

\[
\begin{aligned}
\operatorname{costZone}(A,D)
&=\frac{A\pi^2}{2}+16A\pi^4+3D\pi^2,\\
\operatorname{cartWeight}\operatorname{costZone}(A,D)
&=A+\frac{A}{32\pi^2}+\frac{3D}{16\pi^2}.
\end{aligned}
\]

Using the exact shell integral, `absoluteGeode` therefore proves

\[
\boxed{
\left|
\operatorname{alphaPay}(b,\operatorname{profitable}(F))
+\frac{11G.\mathrm{casimir}}{24\pi^2}\log(\mu^{-1})
\right|
\leq A+\frac{A}{32\pi^2}+\frac{3D}{16\pi^2}.
}
\]

No residual region is omitted. The constant is independent of `μ`
when the two hypotheses hold with the same `A,D` for the entire allowed
family. This quantifier order is exactly what the physical supplier must
provide before choosing the block factor.
[Three-region proof and its constant][momentum]

## 8. Connect the sign and normalization to the running law

The actual supplier uses `μ = L⁻¹`, where the block factor `L ≥ 1`.
The preceding inequality becomes

\[
\left|
\operatorname{alphaPay}(b,\operatorname{profitable}(F))
+G.\mathrm{slopeConstant}\log L
\right|
\leq A+\frac{A}{32\pi^2}+\frac{3D}{16\pi^2}.
\]

The coefficient of `log L` in the kinetic correction is negative; the
complete finite-`L` correction retains its bounded remainder. In the actual
coupling reset it enters the coarse inverse coupling; reversing
the relation to compare fine minus coarse yields the positive increment
in `History.Running`. The nonlinear reset tolerance and additional regular
pieces have their own paid bounds. A bounded determinant remainder alone
does not establish the full history estimate.

For the source's SU(2) normalization, the independently derived physical
color metric gives `G.casimir = 8`. Hence

\[
G.\mathrm{slopeConstant}
=\frac{11\cdot8}{24\pi^2}
=\frac{11}{3\pi^2}.
\]

The conventional inverse coupling is the source's `C.beta(N,p)/4`, so
its logarithmic coefficient is

\[
\frac14\frac{11}{3\pi^2}=\frac{11}{12\pi^2}.
\]

The source coupling, action and color trace are unchanged. This calculation
determines the leading logarithmic coefficient and the displayed bounded
one-step error under its exact hypotheses. It does not determine a two-loop
coefficient or replace the calibrated-history construction.
[Normalization derivation](../foundational_derivations.md) ·
[Uniform history argument](history_selection_and_running.md)

## Source and verification boundary

The substantive proofs read here are `trace_log`, the full color/vector
trace lemmas, `haloRate`, the compact differentiation-under-the-integral
argument, all moment identities, `poleSpin`, and `absoluteGeode`. The
upstream `Rally` estimates and their physical pre-block constants remain
separately recorded supplier work. In particular a single transverse
reading does not imply the complete kinetic quadratic form without the
actual Ward, color-invariance, lattice-symmetry and analytic-jet theorem.

`one_loop_coefficient_source_registry.json` records the exact read
declarations and file hashes. Its checker is a lexical/file-identity
check; it does not constitute a Lean execution or a semantic proof audit.
The official full replay has its own independent status.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[onshell]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Joint/OnShell.lean
[completion]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Joint/Completion.lean
[fourier]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Fourier.lean
[lattice]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Lattice.lean
[weights]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Weights.lean
[bubbles]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean
[vertices]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean
[propagators]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Propagators.lean
[momentum]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean
[colors]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean
[casimir]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Casimir.lean
