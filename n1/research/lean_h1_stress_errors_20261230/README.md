# Three noisy stress readings or their three cumulative totals

[Lean entry](StressNoise/Result.lean) · [Conditional gap](StressNoise/Gap.lean) · [Reproduction](REPLAY.md) · [Exact calibration](../lean_h1_stress_calibration_20261230/README.md)

Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for this H1 conditional reduction on 30 December 2026. Import `StressNoise.Result` and open `XuGap.StressNoise`.

At each radius, the exact calibration uses three values of a sum of squared heat errors. The new theorem [gap_from_check](StressNoise/Gap.lean) accepts either individual readings with exceptional radii of density zero or three running totals with sublinear error. **The readings can be signed.** Neither the common stress coefficient nor an upper bound on its reciprocal is part of the input.

## What must be observed

Retain the continuum sector, field chart, parity, label coverage, momentum centers and test schedule of the [parent argument](../lean_h1_stress_calibration_20261230/README.md). Choose one heat time $t\ge 0$. For the ordered pair of tests scheduled at integer radius $n$, put $p_n(x)$ equal to the sum of the two squared heat errors in reciprocal stress $x=1/\kappa$. Use the zero polynomial when the schedule has no cleared pair. The function [tape](StressNoise/Tape.lean) specifies the resulting quadratic even at $x=0$ by interpolation. The ideal triple is

$$
a_n=(p_n(1),p_n(2),p_n(3)).
$$

The protocols below each have an accuracy hypothesis and a test on data. The hypothesis must be established independently. Each test is equivalent, under its corresponding hypothesis, to the existence of **one** $\kappa\ne 0$ satisfying `weakNormalization C κ` for the whole chart.

For a triple $u$, let $Q_u$ be its interpolating polynomial of degree at most two. Set

$$
m_k(u)=\min_{|x|\le k} Q_u(x),\qquad G_k=2k^2+8k+7.
$$

[Box](StressNoise/Box.lean) computes this minimum using the two endpoints, and the stationary point when the quadratic is strictly convex and the point belongs to the interval. This rule covers constant, affine and concave fits.

### Individual readings

For each $\delta>0$, require that the radii with $\|u_n-a_n\|_\infty>\delta$ have natural density zero. There is no size restriction on the errors at those radii. [Outliers](StressNoise/Outliers.lean) gives an equivalent criterion using clipped errors.

Accept if some fixed $k\in\mathbb N$ satisfies

$$
\liminf_{N\to\infty}\frac1N\sum_{n<N}
  \max\bigl(0,\min(1,m_k(u_n)/G_k)\bigr)=0.
$$

[Test](StressNoise/Test.lean) also proves equivalence with convergence of the entire sequence of means to zero.

### Three cumulative totals

At prefix length $N$, take a single triple $v_N$ with
$\|v_N-\sum_{n<N}a_n\|_\infty=o(N)$. These may be measured directly. If $v_N=\sum_{n<N}u_n$, the criterion allows cancellation of signed errors within each channel. Accept if some fixed $k\in\mathbb N$ has arbitrarily late prefixes with $m_k(v_N)<N\epsilon$ for every $\epsilon>0$. Here the fit is made **after summation**, with a common minimizer for the whole prefix. See [Prefix](StressNoise/Prefix.lean) and [Global](StressNoise/Global.lean).

[Characterization](StressNoise/Result.lean) combines the two tests for a stream of triples. Their accuracy requirements are independent. Around the constant triple $(1,1,1)$, [alternating](StressNoise/Alternate.lean) between all zeros and all twos gives bounded cumulative error but no accurate samples at tolerance $1/2$. Conversely, [adding $n$ at square indices](StressNoise/Spikes.lean) in each channel gives a sparse exceptional set but fails the signed cumulative bound.

## Why one fixed box works

The sum of absolute values of the Lagrange basis at $x$ is bounded on $[-k,k]$ by $G_k$. At $-k$ the signs are $+,-,+$, and the bound is attained. Thus changing the three readings by at most $\delta$ changes the minimum by at most $G_k\delta$, and the clipped normalized score by at most $\delta$. [Sharpness](StressNoise/Extremal.lean) holds even for two globally nonnegative quadratic curves. Take

$$
p(x)=(x+k+1)^2/4,\qquad q(x)=p(x)+\delta(2(x-2)^2-1)
$$

with $0<\delta\le1/4$ and $(4k+8)\delta\le1/2$. The changes at the three settings are $\delta,-\delta,\delta$. Both minima occur at $-k$ and both error bounds are equalities.

If the common normalization exists, choose one $k\ge |1/\kappa|$. Every ideal summand vanishes at the same point. The ideal pooled minimum and all the individual minima then vanish. Conversely the parent's clipped unrestricted loss is bounded by the ideal quadratic at **every** point of the box. For the first protocol its mean is bounded by $G_k$ times the mean of the ideal clipped normalized scores. For the second, the sum of the losses is bounded by the ideal pooled minimum. Passing through the corresponding error estimate recovers arbitrarily small means of the parent loss. The [exact recovery theorem](../lean_h1_stress_calibration_20261230/Calibration/Recover.lean) then produces a common nonzero coefficient.

The quantifier on $k$ matters. [Escape](StressNoise/Escape.lean) gives $(hx-1)^2$ with $h\downarrow0$. Its three readings approach those of the constant $1$ but its minimum is zero as soon as the box contains $1/h$. Unrestricted minimization is discontinuous in these data. Both the sharpness example and this obstruction concern the quadratic observation model.

## Scope

The final application gives vacuum annihilation, a positive closed energy window with exactly the vacuum line, and a joint spectral mass bound, with the other continuum, Ward, short-distance and surface hypotheses unchanged. This is an asymptotic criterion. Construction of the sector, physical registration of the readings and the accuracy guarantees remain external. No microscopic existence or score change is claimed.
