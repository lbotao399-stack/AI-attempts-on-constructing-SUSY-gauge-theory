# Local force and action cost at fixed coarse field

[Auxiliary equations](EQUATIONS.md) · [Common Haar source](PUSHDOWN.md) · [Construction](CONSTRUCTION.md) · [Verification](VERIFY.md)

`ChargeLimit.Force` treats the gauge-density part $D_{e,A}$ of the
differentiated action on the actual $2N$ torus. The main estimates
are [`weak_scale`](ChargeLimit/ForceWeak.lean),
[`joint`](ChargeLimit/ForceJoint.lean) and
[`fixed_loss`](ChargeLimit/ForceUniform.lean). They apply to every
`Paper.IsCutoff` and every period $N\ge1$. They address the local
[Step 25 replacement and hard-read argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bda7ea8b776786ac8ea654d938eb7bdda11b9c3a/n1/research/native_referee_source_packet111_20261230/PR1639-Step25-actual-undivided-fine-force-derivative-mark-replacement-rare-owner-source-dec30.md).
All estimates below are **before vacuum normalization**.

## Which factors are differentiated

Let $p$ run over the $M$ active positive fine plaquettes, $g_p$ their
SU(2) matrices, $c_p=c(g_p)$, $T(g)=\Re\operatorname{tr}(g)$ and
$d(g)=\|g-1\|_{\rm op}$. The [exact identity](ChargeLimit/ForceTrace.lean)
$2E(g)=d(g)^2$ uses $E(g)=1-T(g)/2$. Write

\[
 A=\sum_p E(g_p),\qquad
 W_z=\prod_p e^{zT(g_p)/2}c_p,\qquad
 \rho_b=e^{-bA}\prod_p c_p .
\]

Here $z$ can be complex. At real coupling $W_z$ is exactly
`Paper.wilsonWeight`, including the factor $e^{zM}$. For either
oriented turn of [the two equations](EQUATIONS.md), with fine
edge $e$, write a dot for differentiation at zero. There are
[exactly six](ChargeLimit/ForceSix.lean) incident plaquettes.
Each contains the link once, including at period $2N=2$.
[`derivative` and `weighted_score`](ChargeLimit/ForceDerivative.lean)
give the actual product derivative

\[
 F_z=\dot W_z=\sum_{p\ni e}
 \left(\prod_{q\ne p}e^{zT(g_q)/2}c_q\right)e^{zT(g_p)/2}
 \left[(z/2)\dot T_p c_p+\dot c_p\right].
\]

Every summand vanishes when $W_w=0$ for **any** $w$
([`support`](ChargeLimit/ForceSpare.lean)). No logarithm of a
vanishing function is needed. This also identifies $F_z$ at
real coupling with the precise undivided derivative in `Push.D`.

## Why a full density survives

[`collar`](ChargeLimit/ForceCollar.lean) constructs $C\ge1$ bounding
$c$ and the absolute first two derivatives of its smooth trace
function on the trace range. Constants may depend on that choice.
The central facts for the [Pauli orbit](ChargeLimit/ForceCurve.lean)
are $T(t)=T(0)\cos t+\dot T(0)\sin t$,
$|\dot T(0)|\le2d(g_p)$ and $|\dot T(t)|,|\ddot T(t)|\le2$.
The second derivative of $c$ along this orbit is bounded above by
$6C$. The global [quadratic upper bound](ChargeLimit/ForceGlaeser.lean)
and $c\ge0$ give $|\dot c_p|^2\le12C c_p$, including at zeros.

Put $b=\Re z$, $\widehat F_z=e^{-zM}F_z$ and

\[
 R_{e,b}=e^{-bA}\sum_{p\ni e}\prod_{q\ne p}c_q,\qquad
 L_z=12C\left((|z|/1000)^2+12\right).
\]

The [termwise square estimate](ChargeLimit/ForcePoint.lean) uses
$d(g_p)\le1/1000$ whenever the term is nonzero. By Cauchy–Schwarz
on the six faces, [`full`](ChargeLimit/ForceFull.lean) and
[`shifted`](ChargeLimit/ForceShift.lean) give

\[
 |\widehat F_z|^2 \le \rho_b L_z R_{e,b}.
\]

Thus only the second density can lose a cutoff, one per summand.
Both retain every Wilson exponential. On a weak read one can
retain every cutoff on both sides. There exists $r>0$ with
$c(g)\ge c(1)/2$ for $d(g)\le r$.
For $|z|\ge1$, $t>0$, $B\ge0$ and
$d(g_p)\le tB\le r$ on all six faces,
[`weak_scale`](ChargeLimit/ForceWeak.lean) proves

\[
 \frac{4}{|z|t}|F_z|\le\frac{144CB}{c(1)}|W_z|.
\]

Only the six tested faces must be weak. No assumptions on
other plaquettes, no plateau assumption on $c$ and no factor
counting an enlarged window enter this bound.

## Simultaneous failed faces and the conditional integral

On the blocked field $V=\operatorname{fermionLinks}(U)$ let $d_s(V)$
be the same distance for coarse square $s$. The four fine tiles
per square have [distinct parity tags](ChargeLimit/ForceTiles.lean).
The [tile map is injective](ChargeLimit/ForceTileMap.lean) on all
pairs of coarse square and corner. The actual loop splitting into
four conjugates and the square-of-a-sum inequality give, for
every set $J$ of distinct coarse squares,

\[
 \sum_{s\in J} d_s(V)^2\le 8A(U).
\]

See [`action_lower`](ChargeLimit/ForceCoarse.lean). In particular,
$m$ coarse failures at $d_s\ge\delta\ge0$ force
$A\ge m\delta^2/8$. For distinct fine failures the
[corresponding cost](ChargeLimit/ForceFlags.lean) is $m\delta^2/2$.

The following [integral inequality](ChargeLimit/ForceRare.lean)
allows arbitrary correlated bounded measurable complex marks $f,g$
on a compact probability space with continuous fine field $U$.
It also holds for finite measures. Assume $A\ge H$ wherever $fg\ne0$.
For any retained coupling $b'\le b$,

\[
 \left(\int|\widehat F_z f g|\right)^2\le
 e^{-2(b-b')H} L_z
 \left(\int\rho_{b'}|f|^2\right)
 \left(\int R_{e,b'}|g|^2\right).
\]

The unshifted, same-coupling version is [`joint`](ChargeLimit/ForceJoint.lean).
In particular this applies to both Haar sections at each $V$.
For the pushed derivative take $f=1$, $g=\phi(O)$ for any tame
Grassmann-valued mark $O$ and linear coefficient $\phi$. Write
$\int_V$ for integration against the common conditional Haar law.
[`conditional_hard`](ChargeLimit/ForceHard.lean) specializes the
bound to $\phi(D_{e,O}(V))$ at real coupling, by the triangle
inequality. Zero fibers are included pointwise.

## Quantifiers of the paid estimate

Set $S=\exp((\log\log\gamma)^2)$, $\delta=S/\sqrt\gamma$,
$\gamma>0$. [`threshold_zero` and `paid`](ChargeLimit/ForceThreshold.lean)
prove $\delta\to0$ and $\gamma^k e^{-a S^2}\to0$ for each $a>0$
and $k\in\mathbb N$. Choose $b'=\gamma/2$.
For each $k$ and all sufficiently large $\gamma$, **simultaneously**
for every period, direction, edge, mark, linear coefficient, coarse
field and nonempty set of $m$ failed coarse squares,
[`fixed_loss`](ChargeLimit/ForceUniform.lean) gives

\[
 \gamma^k |e^{-\gamma M}\phi(D_{e,O}(V))|^2
 \le 156C e^{-m S^2/16}
 \left(\int_V \rho_{\gamma/2}\right)
 \left(\int_V R_{e,\gamma/2}|\phi(O)|^2\right).
\]

The proof pays the actual $L_\gamma$ together with the fixed power.
The two integrals on the right remain at the reduced coupling.
A comparison of those integrals with the physical signed denominator
could cost volume. The bound alone gives no uniform estimate on
that ratio. A constructive application still needs control of the
marked expansion and its normalization, as well as of the separate
overlap derivative and its contacts. A general failed block need
not furnish a distinct bad square per label. Applying this estimate
to a block roster requires a packing statement for its actual failures.
