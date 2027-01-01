# Nonlinear one-loop expansion across periods

[Mixed operator bound](GAUGEBOUND.md) · [Log determinant](PANEL.md) · [Global minimum](GLOBALGAP.md) · [Exchange](EXCHANGE.md) · [Verification](VERIFY.md)

Fix the article cutoff $c$. Write $V(A)$ for `Tree.lift A 1`,
$B_N$ for `Fluctuation.gaugeLoop c` and $G_N$ for its real coarse
Hessian at zero. Thus $B_N(V)=\tfrac12\log\det H_V-\log Q(V)$ at the
global minimum. $Q$ is the actual plaquette cutoff product. Norms use
all real link and colour entries, without a volume average.

## The two neighborhoods

[`FreeHessian.gauge_cubic`](ChargeLimit/LoopUniform.lean) gives
$\delta,C>0$ independent of $N$ such that $\|A\|_2^2<\delta$ implies

$$
 \left|B_N(V(A))-B_N(1)-\tfrac12G_N(A,A)\right|
 \le C\|A\|_\infty\|A\|_2^2 .
$$

[`branch_expansion`](ChargeLimit/LoopUniform.lean) gives the same
quadratic term and order of error on a uniform **sup-norm** ball
for the local stationary branch. This larger domain refers to the
solution of the stationary equations in the small chart. We identify it
with the global minimizing field on the small-total domain above.

[`FreeHessian.varying`](ChargeLimit/LoopVarying.lean) allows arbitrary
periods $N_i$ and directions $A_i$ with bounded total squared norm.
For $t_i\to0$ eventually nonzero,

$$
 \frac{ B_{N_i}(V(t_i A_i))-B_{N_i}(1)}{t_i^2}
 -\tfrac12 G_{N_i}(A_i,A_i)\longrightarrow 0 .
$$

The leading term may itself depend on $i$.
[`relative`](ChargeLimit/LoopVarying.lean) allows $0<\|A_i\|_2^2<\delta$
and $\|A_i\|_\infty\to0$. The error divided by $\|A_i\|_2^2$ then
tends to zero even if the total mass stays away from zero.

## Proof

1. Combine the [nonlinear trace estimate](PANEL.md) with a
   [single-face Taylor bound](ChargeLimit/LoopLocal.lean) for
   $-\log c$ near the identity. Both linear terms vanish.
   [Summation](ChargeLimit/LoopSum.lean) costs a factor of six.
   The resulting [fine bilinear form](ChargeLimit/LoopQuadratic.lean)
   $D$ obeys $|D(X,X)|\le J\|X\|_2^2$ uniformly.
2. Let $X$ be the actual stationary lift and $Y$ its linearization,
   the [rooted optimum](FOREST.md). The [section estimates](CUBIC.md)
   control both total masses by $K\|A\|_2^2$ and
   $\|X-Y\|_2\le P r\|Y\|_2$, where $r$ is a fixed multiple of
   $\|A\|_\infty$. [Rescaled polarization](ChargeLimit/LoopBalance.lean)
   yields
   $2r |D(X,X)-D(Y,Y)|\le J(r^2\|X+Y\|_2^2+\|X-Y\|_2^2)$.
   [`branch_cubic`](ChargeLimit/LoopLift.lean) concludes the estimate
   with $D(Y,Y)$, including the zero field.
3. [Read back](ChargeLimit/LoopPoint.lean) the exact shifted determinant
   and amplitude at the global minimum. At each fixed period both the
   Taylor estimate and the [Fréchet response](TRANSVERSE.md) give the
   limit of the same secants. [Uniqueness](ChargeLimit/LoopReading.lean)
   gives $D(Y,Y)=G_N(A,A)/2$. The uniform bound itself was obtained
   before this identification, so no uniform differentiability of an
   implicit function is being inferred from a fixed-volume limit.

This is an estimate on the first gauge coefficient as a function of
the background. It does not by itself bound the error in extracting
the coefficient from a finite-$\beta$ integral. It does not estimate
the additional massless Pfaffian term.
