# Free inverse, response and the exact Schur tangent

[Construction](CONSTRUCTION.md) · [Stationary action](STATIONVALUE.md) · [Stationary section](STATIONARY.md) · [Uniform coercivity](SMALLCHART.md) · [Linear solution](FOREST.md) · [Verification](VERIFY.md)

Use the anchored coordinates of [the stationary section](STATIONARY.md).
Write $\Pi$ for zeroing the fixed entries, $H=D^2S_s(X)$,
and $B=\Pi H$ for the free output rows, acting also on mixed input.
[`Chart.Ready.derivative`](ChargeLimit/GreenOperator.lean) identifies
$B$ with the Fréchet derivative of the actual projected gradient.

## Uniform inverse at arbitrary small background

For $|s|\le r$ and $\|X\|_\infty\le r$,
[`Chart.Bounds.green`](ChargeLimit/GreenSolve.lean) is a real
continuous linear map $G$ on all fine coordinates satisfying

$$
 \Pi G=G,\qquad BG=\Pi,\qquad GBY=Y\quad(\Pi Y=Y).
$$

[Both inverse identities](ChargeLimit/GreenInverse.lean) hold even at
period one. The inverse is extended by zero on reserved data. The
operator norm in maximum norm is bounded, uniformly in $N,s,X$.
The [row estimates](ChargeLimit/GreenUniform.lean) control **absolute**
sums. For $Q_n(i)$ the fine cube about $i$ and constants independent
of $N,s,X,i$,

$$
 \sum_j|G_{ij}|\le M,\qquad
 \sum_{j\notin Q_n(i)} |G_{ij}|\le Dq^n,\qquad 0<q<1.
$$

An affine iteration on projected coordinates solves the free equation.
Finite propagation and the unnormalized square estimate give the
same summable Lipschitz bounds as in the nonlinear proof. A bounded
[sign vector](ChargeLimit/GreenMass.lean) supported on the complement
of the cube reads out the whole absolute tail.

## Differentiate the stationary equation

Let $X$ be the stationary fine configuration at prescribed data $V$.
At every interior input $\|V\|_\infty<\delta$, the derivative of
`Bounds.actual` is

$$
 R=I-GB .
$$

The raw input map allows any real fine array $V$ before solving
away its free entries. The derivative of the physical section on
coarse coordinates is $R$ composed with the crossing map `seed`.
[`Bounds.differential` and `lift_derivative`](ChargeLimit/GreenDifferential.lean)
use the original stationary equation in a neighborhood and the
Lipschitz estimate to control the Fréchet remainder. They do not
differentiate the clipping function. [`Bounds.response_exp`](ChargeLimit/GreenTail.lean)
gives an absolute row tail for $R$ outside $Q_{n+1}$ of order $q^n$.

For every input $Y$, $RY-Y$ is free and $BRY=0$.
[`Bounds.variational`](ChargeLimit/GreenLeast.lean) proves
$H[Z,Z]\ge H[RY,RY]+|Z-RY|_2^2/128$ whenever $Z-Y$ is free.
At $s=0$, $X=0$, [`Bounds.tangent`](ChargeLimit/GreenTangent.lean)
therefore gives the exact identity

$$
 D\,\mathrm{lift}_{0}(0)[A] =
 \mathrm{encode}\bigl(\mathrm{Forest.optimum}_N(A)\bigr).
$$

Here `lift` denotes `Chart.Bounds.lift`, the nonlinear stationary
section. Its derivative matches the separately constructed unique
tree-gauge Schur minimizer on the [same affine fiber](ChargeLimit/GreenFiber.lean).
This comparison is deterministic. No integrated quantum response or
large-volume exchange is used.
