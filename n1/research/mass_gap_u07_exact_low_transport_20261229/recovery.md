# The low angle is the exact reconstruction criterion

[Overview](README.md) · [Finite range](local.md) · [Measured words](measured.md)

Write $D$ for the original massless half-overlap, $H=D^\dagger D$
and $E=\mathbf1_{[0,q]}(H)$, $q>0$. All norms are counting norms.
The native measurement $B$ may have deficient rank. Set
$$
 N=(BB^\dagger)^{+1/2}B,\qquad P=N^\dagger N,\qquad Q=1-P,
$$
where $+1/2$ takes the positive inverse square root on the positive
spectrum and zero on the kernel. Here $N$ denotes the normalized
map, with the lattice cutoff index suppressed. The
[Gram expansion](SharpLowGram.lean) and [polar identities](SharpLowPolar.lean)
give $BP=B$, $\ker P=\ker B$ and $\|Nx\|=\|Px\|$. No spectral
restriction precedes this normalization.

## 1. From the recorded paths to the angle

Let $R$ be the spacing ratio between the output and the microscopic
lattice and $W$ the sum of the literal wave exponents. Write
$\sigma=e^{W/2}/\sqrt R$ and
$$
 (Bx)(i)=\sigma (Ax)(i),\qquad
 (Ax)(i)=R^2\sum_{z,\pi}p_{i,z,\pi}U_{i,z,\pi} x(z).
$$
The paths include all signed spin transitions. The weights are
nonnegative with row sums one and column sums $R^{-4}$ over all
roots and path labels. This is `Calibrated` in
[SharpSeaSelected](SharpSeaSelected.lean). It gives $\|A\|\le1$.
$R^4$ times the sum of the row variances is precisely
$\|x\|^2-\|Ax\|^2$ by [variance](SharpLowVariance.lean).

Here is the finite [cover](SharpLowCover.lean) sufficient for a
loss bound. Allow the cover to depend on the particular $x=Ex$.
Charge the input of irregular roots to a nonnegative site function
with sum at most $G\|x\|^2$. At each regular root use $R^4$ trial
centers. For each path and center, express the difference of its
transported value and the center as a sum along a route of length
at most $\ell$, plus an error of norm at most $\delta\|x(z)\|$.
Each route increment has squared norm bounded by the field on the
edge it uses. Suppose the edge field has total at most $J\|x\|^2$
and that the sum of path weights times visits to any one edge,
counting every center, is at most $C$.

A variance is at most the mean squared distance to any trial center.
Averaging over centers cancels $R^4$. Cauchy–Schwarz along each
route, followed by the [weighted visit sum](SharpLowTraffic.lean),
then gives
$$
 \|x\|^2-\|Ax\|^2 \le (G+2\ell C J+2\delta^2)\|x\|^2 .
$$
The last term uses the column sum with the $R^4$ trials restored.
[Exposure](SharpLowSelection.lean) asks that the parenthesis be
at most $c^2$, $0<c<1$, for every low vector. It implies
$$
 \sigma^2(1-c^2)\|x\|^2\le\|Bx\|^2\le\sigma^2\|x\|^2,\qquad
 \|QE\|\le c .                                                     \tag{1}
$$
Indeed $A=AP$ so $\|Ax\|\le\|Px\|$. All subsequent exact
reconstruction statements need only the last inequality in (1).
The raw iteration also uses the first one.

By duality $\|EQ\|\le c$. Thus for **every** $x\in\ker B$,
$$
 \|Dx\|^2\ge q\|(1-E)x\|^2\ge (1-c^2)q\|x\|^2.                       \tag{2}
$$
This covers mixed vectors. [Visible.hidden](SharpLowGap.lean) gives
the original `Sprint07.Actual.HiddenGap` implication at every lower
cut and squared floor at most $(1-c^2)q$. The physical squared floor
is $(1-c^2)q/a^2$. The same proof identifies the original weighted
optimal-row condition. No commutation of $P$ and $H$ was used.

## 2. A map that exists on all histories

Take $F=E$. A buffered alternative uses the real multiplier
$\max(0,\min(1,(q-t)/(3q/4)))$ at energy $t$, equal to one through
$q/4$ and zero from $q$ on. Set
$$
 V=QF,\qquad V_0=\frac{c}{\max(c,\|V\|)}V,\qquad
 T=(1-V_0)^{-1}P .
$$
[Clamp](SharpLowClamp.lean), [inverse](SharpLowInverse.lean) and
[transfer](SharpLowTransfer.lean) give a unique solution
$Tx=Px+V_0Tx$ at every rank. The correction is in $\ker P$. Thus
$$
 PT=P,\quad TP=T,\quad T^2=T,\quad \ker T=\ker B,\quad BT=B .
$$
The orthogonal splitting of the solution gives
$$
 (1-c^2)\|Tx\|^2\le\|Px\|^2,\qquad
 (1-c^2)\|(T-P)x\|^2\le c^2\|Px\|^2 .
$$
It also gives $(1-c^2)\|(1-T)x\|^2\le\|x\|^2$, by bounding
$\|Qx\|+\|(T-P)x\|$ with two-dimensional Cauchy–Schwarz.
See [bounds](SharpLowCap.lean) and [residual](SharpLowResidual.lean).

On (1) the scaling is one, also for the buffered version since
$F=EF$ and $\|F\|\le1$. Every $x=Fx$ solves the equation with
$Tx=x$. For the sharp version this includes **all** of $E$, including
the endpoint $q$. Each row $f$ now acts on the normalized output
as $fTN^\dagger$, with norm at most $\|f\|/\sqrt{1-c^2}$, and
$$
        fTN^\dagger Nx=fTx .
$$
This is [read_back](SharpLowObservation.lean). If $f=gB$, the
result is $gBx$ on every history. The coefficient bound here is on
the normalized measurement. Passing to an unnormalized output by
a general Moore–Penrose inverse could be arbitrarily expensive.
[The finite iteration](local.md) avoids that operation.

## 3. Optimality, noise and uniqueness

Take the sharp version on (1). Put $z=Tx$. It satisfies
$Q(1-E)z=0$. For any $y$ with $By=Bx$, $y-z\in\ker B$, hence
$$
 \|(1-E)y\|^2=\|(1-E)z\|^2+\|(1-E)(y-z)\|^2 .
$$
By (2) in its projection form, the last term is at least
$(1-c^2)\|y-z\|^2$. Thus $z$ is the unique minimizer of the high
norm among all inputs with these measurements.
See [Angle.best and Angle.unique](SharpLowOptimal.lean).

On a perturbed normalized record $Nx+r$ this yields
$$
 \sqrt{1-c^2}\,\|x-TN^\dagger(Nx+r)\|
       \le \|(1-E)x\|+\|r\|.                                      \tag{3}
$$
For $r=0$, the right hand side is at most $\|Dx\|/\sqrt q$.
Conversely, if **any** function $D_0$ on the output satisfies
(3) for $r=0$ in place of $TN^\dagger$, the zero input gives
$D_0(0)=0$. Testing all $x\in\ker B$ gives $\|EQ\|\le c$, so
$\|QE\|\le c$. This proves [minimax](SharpLowMinimax.lean).
The sharp coefficient is determined by the actual angle when
$\|QE\|>0$. If $\|QE\|=0$ the construction reduces to $P$ and
one may take the limit $c\downarrow0$. The degenerate case $E=1$
with full visibility has zero noiseless model error.
[angle_iff_right](SharpLowSharp.lean) separately characterizes the
same angle by a linear exact right inverse with the stated norm.
[Noise](SharpLowNoise.lean) proves (3) with arbitrary output noise.

## 4. Rank changes and symmetries

The Borel argument never chooses a measurable ordered eigenbasis.
For a real scalar function with closed graph,
[a certificate](SharpLowCertificate.lean) consists of finitely many
real eigenvalue and function-value pairs and operators adding to one
whose images lie in the corresponding eigenspaces. The unique resulting
multiplier is a sum of these operators with their function values.
Intersect the joint graph with bounded closed witness and output
balls and a closed output test. Projection along compact factors is
closed. A countable union over balls gives the required preimage.
See [graph projection](SharpLowGraph.lean) and [spectral calculus](SharpLowVary.lean).

The reciprocal square root with zero value at zero has closed graph.
The closed low cut is a pointwise limit of continuous ramps that are
already one at $q$. These facts give [the full polar factor](SharpLowRandom.lean),
[the sharp multiplier](SharpLowLimit.lean) and
[the event $\|QE\|>c$](SharpLowEvent.lean). Even the cover witnesses
need no measurable selection. The event is contained almost surely
in any charged geometric exception implying exposure off that exception.

[Frame transport](SharpLowSymmetry.lean) needs an additive norm-preserving
bijection on inputs respecting real scalars, intertwining the kinetics
and identifying the two measurement kernels. It intertwines $T$, even
if the output dimensions or singular values change. This covers the
linear and antilinear cases whenever those hypotheses hold. It makes no
choice of individual vectors at a degenerate eigenvalue.
