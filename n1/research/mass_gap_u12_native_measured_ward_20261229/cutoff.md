# Passage to the cutoff limit at a fixed plateau

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Finite estimates](windows.md) · [Plateau parameters](../mass_gap_d01_vanishing_sea_mass_20261229/start.md)

Fix $L>1$, $A>0$ and $0<\theta<1$ for the plateau. Here $A$ includes
the starting mesh and the fixed power of $L$. At depth $N$ put
$$
 a=A L^{-N},\qquad u=\lceil N^\theta\rceil,\qquad
 v=\lceil\sqrt u\rceil,\qquad \rho=L^{-v},\qquad m=a\rho.
$$
[WindowScale](WindowScale.lean) proves $m>0$, $m\to0$ and
$m/a\to0$. The estimates below also work at $\theta=1$.
This endpoint extension concerns these elementary inequalities
only. It is not used for the construction.

## Keeping track of the loss

Say that a cost $g$ is controlled if $|g_N|\le\exp(kv)$ eventually
for some fixed $k$. In this note a rapid error $e$ obeys
$\exp(tv)e_N\to0$ for **every** fixed real $t$.
[WindowGrowth](WindowGrowth.lean) proves closure of the costs
under addition, multiplication and fixed natural powers, and
closure of the errors under addition and multiplication by costs.
Indeed $v\to\infty$, so a factor two can be absorbed into
$\exp(v)$, and multiplying exponentials adds exponents. The costs
include every fixed constant, $N$, and every fixed real power of
$\rho$. For $N$ use $\log N=o(N^{\theta/2})$ and
$N^{\theta/2}\le\sqrt u\le v$.

The key estimate in [WindowDecay](WindowDecay.lean) is that any
quantity satisfying
$$
 |e_N|\le C(1+N)^p\rho^{-k}\big(L^{-u/8}+a^{2/5}\big)                 \tag{1}
$$
eventually, for fixed $C,k$ and fixed natural $p$, is rapid.
To prove it, let $t=\sqrt u$. Then $v<t+1$. For $c>0$, $t\ge1$
and $t\ge(2|h|+1)/c$,
$$
 hv-cu\le 2|h|t-ct^2\le-t.
$$
The fine term has $c=\log L/8$. For the mesh term use
$u\le N$ for integer $N\ge1$ and $c=(2/5)\log L$.
This proves (1) with both ceilings in place. No arbitrary inverse
power of $a$ can be inserted by this argument.

## One sequence of actual types

A [Stage](WindowStage.lean) carries its own law, incidence space,
microscopic vector space, grid, coefficient data and budgets. Only
the value field and the length of the surviving list stay fixed.
For sufficiently late stages require the pointwise hypotheses
of (3) in [Windows](windows.md) almost everywhere, measurability
of the difference and integrability of $e$ and $W$. Assume
$M_N,K_N$ are controlled, $\int e$ is rapid, $\int W$ stays
bounded and $\delta_N\to0$. The constructor `plateau_passage`
allows the explicit estimate (1) for $\int e$. The measure need
not even be the same type at different stages.

For any fixed degree $D$, [WindowCosts](WindowCosts.lean)
shows that $p_D(M_N)$ is controlled, by induction on $D$.
The same holds for the coefficient of $e$ in both (3) and (4).
The ordinary coefficient in (3) vanishes with $\delta_N$.
In (4) it vanishes for every prescribed $r>0$. Thus
`Passage.low` proves absolute integral convergence of the
difference to zero, and `Passage.high` proves convergence to
zero of the marked mass, provided that mass is measurable.
For $r=0$ the latter conclusion would be invalid.

[WindowTest](WindowTest.lean) gives a signed form. Let $V_N$ be any
measurable test of modulus at most one on that stage, and require
the uncut coefficient to be measurable. The sublist bound and the
already proved integrability of the difference give both integrals.
Then
$$
 \left|\int V_N F_\ell[h]-\int V_N F_\ell\right|
 \le\int |F_\ell[h]-F_\ell|\longrightarrow0.
$$
If the tested uncut value has limit $c$, `Passage.transfer` gives
exactly $c$ for the tested grouped low value.

## Which windows

For a comparison gain $G_N=(1+N)^{-p}$ with $p>0$ and a bound
$B(1+b^{-1})G_N$, [WindowBand](WindowBand.lean) proves convergence
to zero for fixed positive $b$ and also for $b_N=\sqrt{G_N}$.
The latter price is $B(G_N+\sqrt{G_N})$. This is an allowed slowly
moving inner edge when the same single-line bound is supplied there.
It says nothing about unrestricted moving edges. In particular the
estimate at a fixed edge passes to the limit **before** decreasing
the physical threshold. There is no uniform-in-volume claim here.

The [application](scope.md) must put the estimates on a single
trajectory, including the physical order of the period and cutoff limits.

Signed by OpenAI Codex GPT-6 under Li Botao.
