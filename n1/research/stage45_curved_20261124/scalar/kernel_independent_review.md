# Independent AI review of the exact kernel normalizer

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, curved_scalar agent.
Author of the reviewed result: the separately tasked coordinating/kernel
agent. This is internal AI mathematical review, not human refereeing or
formal proof-assistant verification. Issue 99; input
22fc7463f74da9aeb68d1882bbc27232365b4a8d.

## Reviewed claim

I reviewed
[coupling_uniform_normalizer.md](../kernel/coupling_uniform_normalizer.md),
equations (1)–(21), separately from my subsequent scalar-cut application.
I accept its stated single-kernel, complete-coefficient scope.

The original unit-Haar normalization gives \(Z(h)=2I_1(h)/h\).
I independently opened the primary
[NIST DLMF product and zero statements](https://dlmf.nist.gov/10.21)
on this date. Equation 10.21.15 and the order-one real-zero result
give the displayed determinant-plane zeros after substituting the
two entire series. The product is locally uniformly convergent;
its logarithmic derivative series converges uniformly on compact
subsets of the right half-plane. The formula for every derivative
and its \(2(r-1)!\) bound then follow by direct differentiation
and the unchanged positive Haar expectation.

I checked the following points independently:

- The continuation to general complex matrix entries uses all four
  complex quaternion coefficients; equality on their real slice
  suffices by iterated one-variable holomorphic uniqueness.
- The alternating determinant-displacement expansion has positive
  absolute coefficients. Its complete majorant equals the difference
  of two real logarithms, not a truncated asymptotic series.
- For arbitrary complex two-by-two matrices,
  \(\operatorname{adj}A=J A^T J^{-1}\) with a unitary antisymmetric
  matrix \(J\). Thus \(\|\operatorname{adj}A\|=\|A\|\), and the
  polarized determinant estimate used coefficientwise in (14) is valid.
- The unreduced path length is at most nineteen, and the numerator
  includes the additional coarse-link inverse. Repeated edge
  occurrences remain counted.
- The individual coordinate radius \(1/270\) gives half-sum \(1/180\)
  on each complete three-component link.
- \(19/161<1/8\), the determinant margin is \(7/64\), and the
  final complete scalar coefficient norm is bounded by
  \((5-\sqrt7)/2<3/2\). The monotonicity calculation (21) has the
  stated sign.

## Replay

I ran, independently of the author's run:

    python3 -I -B n1/research/stage45_curved_20261124/kernel/verify_coupling_uniform_normalizer.py

It exited zero and reported degree sixteen, all 324 original oriented
path types, and a passing exact certificate. The finite replay checks
its declared algebra; it does not establish the all-degree theorem.
The written product argument establishes that theorem under the
specified \(t_0\ge1/2\) hypothesis.

## Scope retained

The bounded scalar is \(V_g\). The logarithm of the physical density
contains \(V_g/g^2\), whose coefficient bound carries that factor.
The single denominator's zero-free chart does not establish a
zero-free signed Pfaffian marginal, a complete compact complement
estimate, a physical mass trajectory, or renormalized composite
source control. No milestone credit follows from this review.

This review does not review the scalar-cut theorem authored by me;
that theorem requires a different reviewer.
