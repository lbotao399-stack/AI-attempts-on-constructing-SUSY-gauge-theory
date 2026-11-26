# Inverse moments of the unblocked massless Wilson operator

Use the original bare Wilson measure with any nonzero complementary Pfaffian comass at mass zero and $\beta=4\log N/K$ as in the [two-plaquette calculation](bare_wilson_plaquette_gap.md). For every fixed $p>0$ there is a constant $C_p$ independent of $N$ and the source order such that, for sufficiently large $N$,
$$
\mathbb E\|D_W(0)^{-1}\|^p
\le \mathbb E\|(\operatorname{Re}D_W(0))^{-1}\|^p
\le C_p(1+\beta)^p .
$$
Write $s$ for the least eigenvalue of the nonnegative Hermitian part. It is a lower bound for the least singular value by Cauchy–Schwarz.

**Microscopic tail.** On $s\le u$ choose a unit fine spinor with Wilson half-gradient $W\le u$. Some site has norm at least $N^{-2}$. A shortest path of at most $4N$ edges to any other site changes the site norm by at most $\sqrt{8Nu}$. Thus every fine site has norm at least $1/(2N^2)$ if $u\le1/(32N^5)$. The two plaquette telescopes at each tested site have total squared residual at most $8W$. Their stacked singular value satisfies $s_x^2\le32N^4u$. At the $M=\lfloor N/2\rfloor^4$ disjoint corners of the whole torus, apply the [conditional two-plaquette estimate](bare_wilson_plaquette_gap.md) successively. This gives, for a fixed $A\ge32$,
$$
\mathbb P(s\le u)\le [A(1+\beta)N^4u]^M,
\qquad 0<u\le(32N^5)^{-1}.
$$
In particular $s>0$ almost surely in each such probability law.

**Remaining range.** With $h=\eta/\sqrt{1+\beta}$ from the box proof, choose positive constants $\gamma,\kappa$ with $2592\eta^{-2}\kappa+650\gamma^2<1$. For $0<u\le\kappa/(1+\beta)$ take $L$ to be the integer part of $\min(\gamma/\sqrt u,N/4)$. For sufficiently large $N$ the minimum is at least eight. On the event that every rectangle has at least half its plaquette pairs good, (4) of the box proof gives $s>u$. Hence
$$
\mathbb P(s\le u)\le N^4\exp[-c\min(u^{-2},N^4)] .
$$
Constants absorb integer rounding. Set $u_*=[2A(1+\beta)N^5]^{-1}$. For $M>p$, layer-cake integration over $(0,u_*)$ gives at most $pu_*^{-p}(2N)^{-M}/(M-p)$. On $[u_*,N^{-2}]$ it gives at most $u_*^{-p}N^4 e^{-cN^4}$. On $[N^{-2},\kappa/(1+\beta)]$, for all sufficiently large $N$ one has $4\log N\le c/(2u^2)$ throughout, since $\beta=4\log N/K$. The integral on this range is bounded by
$$
p\int_0^1 u^{-p-1}e^{-c/(2u^2)}\,du<\infty .
$$
The contribution above $\kappa/(1+\beta)$ is at most $[(1+\beta)/\kappa]^p$. The microscopic argument uses exactly zero bare mass.

[Independent AI scope review](bare_wilson_plaquette_review.md)
