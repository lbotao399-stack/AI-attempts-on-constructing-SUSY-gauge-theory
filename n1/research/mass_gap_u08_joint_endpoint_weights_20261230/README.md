# Joint spectral weights on the complete retained fermion vector

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) ·
`overlap-adjoint-20261205` · D01.2 and XuGap U1.U08–U09 ·
Li Botao, operator · OpenAI Codex GPT-6 `/root`, derivation and Lean
author · 30 December 2026 UTC ·
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bc4676a300f5040ee56d31d37c930ac216a631a7)

## What is controlled

A source argument has one spectral label. A Wick contraction
has two ends. On the free fine covariance those ends must have
the same height. If there are uncut retained arguments, the
two displayed ends can contract with different arguments. Their
two labels are then independent. We keep these terms, the
diagonal and **the full uncut retained vector**.

Use periodic $SU(2)$ links with the Wilson weight and collar,
trivial imposed center, angle zero, four antiperiodic spin axes,
one adjoint Majorana Pfaffian and the original reference fit. Use
the positive sea, at $m=a\rho$, in the sources and denominator.
Take the cutoff limit at fixed period before increasing the period.
The physical applications below use the hypotheses and common
delayed prescription of [Transfer](transfer.md). This is research
under #305. No grade changes are proposed.

Write $x=x_N$, $q=a/x$, $r=q x^\delta$ for fixed $\delta\ge0$,
$t=q/r$ and $h(c)=\min(1,c/r)$. The labels $c$ run through the
distinct singular heights of the original fine half-overlap. At
fixed retained stop and period let $Y(\mathbf c)$ be the ordered
centered coefficient vector of $k$ displayed ordinary arguments,
in vacuum units, with all subsets of the retained arguments
available as uncut spectators. The norm is the Hilbert norm of
the exterior coefficients in the increasing monomials. Write
$N_*=\|Y(\varnothing)\|$ for the vector with **no displayed
arguments**, $\pi_m$ for the original normalized massive law
and $\nu_m$ for the positive complete-line weight over this law.
All estimates hold at ties, including height zero.

For a jointly chosen, possibly history-dependent test $g$, set

$$
   V(g)=\sum_{\mathbf c}|g(\mathbf c)|\,\|Y(\mathbf c)\|.
$$

Take the signed Pfaffian at a tuple before the norm. Every
coarsening into joint cells and every contraction on the output
at that tuple costs at most this much. Keep any fixed allowed
contact coefficient $z$ from [Transfer §3](transfer.md).
For each fixed $k$, with the scale and rates specified above,

| Test on the displayed positions | Bound for $\int \lvert z\rvert^2 V(g)^2/N_*\,d\pi_m$ |
| --- | --- |
| $\lvert g\rvert\le\prod_i h(c_i)$ | $t^{2\lceil k/2\rceil}x^{o(1)}$ |
| $\lvert g\rvert\le\sum_i\prod_{j\ne i}h(c_j)$, $k\ge1$ | $t^{2\lfloor k/2\rfloor}x^{o(1)}$ |

Here and below $x^{o(1)}$ in an upper bound means every
prescribed positive power of $x$ eventually. Constants multiplying
the test are allowed. On any event $A$ the corresponding first
moment costs at most the square root of the displayed bound
times $\sqrt{\nu_m(A)}$. Neither row of the table requires a
chiral projection or the removal of a scalar.

**Two positions.** For a bounded test regular only at the joint
origin, $|g(c,d)-g(0,0)|\le C\max(h(c),h(d))$, the entire
difference from the constant test costs at most
$x^{-\delta+o(1)}$ in absolute mean. For $\delta=1$ these
are physical heights $c/a,d/a$. At $\delta=0$ this gives a
subpower bound at the critical scale $a/x$.
[Sharpness](sharpness.md) exhibits a continuous test with
any fixed exponent $0<\gamma<1$ for which the critical bound
fails in a finite family with the same moment scales. It does
not assert failure on the interacting law.

**Any fixed number of positions.** [Marginals](marginals.md)
gives concentration at the all-zero argument for tests whose
anchored differences on each face satisfy the second row and
whose single-position differences satisfy the first. The
difference from the constant test costs at most
$x^{-\delta+o(1)}$. The labels here refer to the arguments
of the whole exterior word. [The earlier mixed-difference
result](../mass_gap_d01_global_observer_joint_low_review_dec29/D01-original-all-rank-joint-spectral-mixed-Lipschitz-concentration-dec28.md)
uses the product condition for labeled ordinary pairs. This
extension uses the same inclusion-exclusion and permits a
missing factor at each face of dimension at least two.

**Two unrestricted positions in a longer word.** In order
$(P,f_c,g_d)$, subtract the explicit multiple
$s_{cd}Y(P)$ where
$s_{cd}=\langle \xi,Y(f_c,g_d)\rangle/N_*^2$ and $\xi$ is
the uncut retained vector. With the weight $\prod_{i\in P}h(c_i)$
the remaining absolute sum costs at most
$t^{\lceil |P|/2\rceil}x^{o(1)}$ in first moment. This
includes arbitrary joint grouping. [Subtraction](subtraction.md)
proves the identity with its exact relative signs and the
bound. The leading scalar remains in the full physical word.

## Dependencies and limits

[Expansion](expansion.md) proves the finite estimates on
one draw. [Transfer](transfer.md) states the original-law inputs,
where comparison is used, the contact hypothesis, and the order
of limits. [Replay](replay.md) gives the Lean and exact arithmetic
checks and the boundary with the written proof.

A general unweighted absolute sum over two independent endpoints
still needs control of the parallel scalar. Unrestricted
matching-by-matching variation with arbitrary uncut spectators,
a sharp zero-sea comparison at each cutoff, uniformity in degree
or period and the unconditional XuGap mass gap remain open here.
