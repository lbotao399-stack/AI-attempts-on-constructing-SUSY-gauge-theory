# Ordered limits of finite Wilson differences

Fix the funded family, one extracted hierarchy $T$, and a single lattice representative $v$ for the physical fields. At fixed period $p$ write $f_p$ for their smooth position row. Let $i$ label one insertion slot and coordinate axis, and let $e_i$ be the corresponding unit displacement. For nonnegative integers $b,c$ with $b+c>0$, the submitted difference at mesh spacing $h$ is

$$
\frac{F(u+c e_i)-F(u-b e_i)}{(b+c)h}.
$$

The fixed-period full mesh limit of every finite ordered list of these differences is the corresponding ordered derivative of $f_p$. Each physical configuration must have distinct insertions modulo the period. [Fixed-period profiles](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Profiles.lean)

To identify the outer limit of a further derivative, write $F_k$ for the preceding derivative of $f_{p(k)}$, $g$ for its limit, and $D_k=\partial_iF_k$. On a compact neighborhood of a separated point $x$, the funded next-difference bound makes $D_k$ equicontinuous for all sufficiently large $k$. Given $\eta>0$, choose $t>0$ so that the segment from $x$ to $x+t e_i$ stays inside the neighborhood and

$$
\sup_{0\le s\le t}|D_k(x+s e_i)-D_k(x)|\le\eta,
\qquad
\left|\frac{g(x+t e_i)-g(x)}t-\partial_i g(x)\right|<\eta.
$$

The mean-value inequality applied to $s\mapsto F_k(x+s e_i)-sD_k(x)$ gives

$$
\left|\frac{F_k(x+t e_i)-F_k(x)}t-D_k(x)\right|\le\eta.
$$

At this fixed $t$, convergence of $F_k$ at both points gives convergence of its quotient to the quotient of $g$. Thus $D_k(x)\to\partial_i g(x)$. Equicontinuity gives uniform convergence on any separated compact. Induction from the zeroth-order raw-site theorem treats every fixed ordered word. [Mean-value estimate and derivative identification](OctoberWilsonDirectionEstimate.lean) · [Induction over mixed derivatives](OctoberWilsonRawDerivatives.lean)

For each fixed stencil word, compact $K$ of pairwise distinct configurations, and positive error, the finite Wilson difference lies within that error of the corresponding derivative of $T.\mathrm{correlation}(\mathrm{none},T.\mathrm{project}\circ v)$ at every raw site tagged in $K$, for every sufficiently large extracted period and every sufficiently fine mesh at that period. The choice of $v$ precedes the stencil word. Shared coordinate projections are allowed. [Funded finite-site theorem](OctoberWilsonDifferentiatedSites.lean)
