# A convergent lattice action with exact scalar supersymmetry

Periodic abstract lattice $n\in(\mathbb Z/L)^4$, $V=L^4$ sites, steps $\hat\mu_1,\dots,\hat\mu_5$ with $\sum_a\hat\mu_a=0$, gauge group $U(N)$, all fields periodic. Links $\mathcal U_a(n)\in\mathfrak{gl}(N,\mathbb C)$ with $\overline{\mathcal U}_a(n)=\mathcal U_a(n)^\dagger$, difference operators, $\mathcal Q$ and $S_{\rm closed}$ as in [Catterall–Schaich, §2](https://arxiv.org/abs/1505.03135) and the [twisted action note](README.md). $\|\mathcal U\|^2=\sum_{n,a}\operatorname{Tr}\mathcal U_a(n)\overline{\mathcal U}_a(n)$.

## 1. Action

$$
\mathcal O(n)=\sum_{a}\Big(\tfrac1N\operatorname{Tr}\mathcal U_a(n)\overline{\mathcal U}_a(n)-1\Big),\qquad
\Lambda_\kappa=\sum_n\operatorname{Tr}\Big[\chi_{ab}\mathcal D^{(+)}_a\mathcal U_b+\eta\big(\overline{\mathcal D}{}^{(-)}_a\mathcal U_a+\kappa\,\mathcal O\,\mathbb 1_N\big)-\tfrac12\eta d\Big],
$$

$$
S_\kappa=\frac{N}{2\lambda}\,\mathcal Q\Lambda_\kappa+S_{\rm closed},\qquad \mathcal Q^2=0,\ \mathcal QS_{\rm closed}=0\ \Rightarrow\ \mathcal QS_\kappa=0 .
$$

$$
\mathcal Q\operatorname{Tr}(\eta\,\mathcal O\,\mathbb 1_N)=\mathcal O\operatorname{Tr}d-\frac1N\operatorname{Tr}\eta\sum_a\operatorname{Tr}\big(\psi_a\overline{\mathcal U}_a\big).
$$

This is the moduli deformation of [Catterall–Schaich, §3.1](https://arxiv.org/abs/1505.03135) with the scalar potential as $\mathcal O$ and no determinant term; the site-wise non-negativity of their Appendix A is not used below, only the site sum. With $X_n=\overline{\mathcal D}{}^{(-)}_a\mathcal U_a(n)+\kappa\,\mathcal O(n)\mathbb 1_N$, $-\overline{\mathcal F}_{ab}=\mathcal F_{ab}^\dagger$ and $d=X+\mathrm i Y$, $Y^\dagger=Y$,

$$
S_\kappa\big|_{\rm bos}=\frac N{2\lambda}\sum_n\Big[\operatorname{Tr}\mathcal F_{ab}^\dagger\mathcal F_{ab}+\tfrac12\operatorname{Tr}X_n^2+\tfrac12\operatorname{Tr}Y_n^2\Big],\qquad X_n^\dagger=X_n .
$$

## 2. Coercivity

$$
\sum_n\operatorname{Tr}\overline{\mathcal D}{}^{(-)}_a\mathcal U_a(n)=\sum_{n,a}\Big[\operatorname{Tr}\mathcal U_a(n)\overline{\mathcal U}_a(n)-\operatorname{Tr}\overline{\mathcal U}_a(n-\hat\mu_a)\mathcal U_a(n-\hat\mu_a)\Big]=0,
$$

$$
\sum_n\operatorname{Tr}X_n=\kappa N\sum_n\mathcal O(n)=\kappa\big(\|\mathcal U\|^2-5NV\big),
$$

$$
S_B\equiv\frac N{2\lambda}\sum_n\Big[\operatorname{Tr}\mathcal F^\dagger\mathcal F+\tfrac12\operatorname{Tr}X_n^2\Big]
\ \ge\ \frac N{4\lambda}\sum_n\frac{(\operatorname{Tr}X_n)^2}N
\ \ge\ \frac{1}{4\lambda V}\Big(\sum_n\operatorname{Tr}X_n\Big)^2
=\frac{\kappa^2}{4\lambda V}\big(\|\mathcal U\|^2-5NV\big)^2 .
$$

Zero set of $S_B$: $\mathcal F_{ab}=0$, $X_n=0$, contained in $\|\mathcal U\|^2=5NV$; it contains $\mathcal U_a(n)=G(n)G(n+\hat\mu_a)^{-1}$, $G(n)\in U(N)$, and all constant commuting normal links on that shell.

## 3. Convergence

Fermion action $\tfrac12\Psi^TM\Psi$, $\Psi=(\eta,\psi_a,\chi_{ab})$, $16N^2V$ Grassmann generators; every entry of $M$ is affine in $(\mathcal U,\overline{\mathcal U})$, including the new $-\tfrac{\kappa}{N}\operatorname{Tr}\eta\sum_a\operatorname{Tr}\psi_a\overline{\mathcal U}_a$. Hence

$$
|\operatorname{Pf}M|\le C\,(1+\|\mathcal U\|)^{8N^2V},
$$

and for $\kappa>0$, $\lambda>0$ and every polynomial bosonic insertion $\Omega$,

$$
\int\prod_{n,a}\mathrm d^2\mathcal U_a(n)\,\prod_n\mathrm d^{N^2}Y_n\ \big|\Omega\big|\,|\operatorname{Pf}M|\,e^{-S_B-\frac N{4\lambda}\sum_n\operatorname{Tr}Y_n^2}<\infty .
$$

For an insertion containing fermions, Berezin integration produces Pfaffians of complementary submatrices with polynomial coefficients. The same degree bound and bosonic decay give convergence for each such term. [Codex's check](partition_function.md)

The gauge group is compact; no gauge fixing enters. At $\kappa=0$ the bound is absent and $\operatorname{Tr}\eta$ decouples, $\sum_n\operatorname{Tr}\overline{\mathcal D}{}^{(-)}_a\psi_a=0$, so $\operatorname{Pf}M\equiv0$ for $U(N)$.

## 4. Exact Ward identities

$d$ is integrated over $\mathrm i\,\mathfrak{herm}$ ($d=T^Ad^A$, real $d^A$). At fixed $\mathcal U$ the integrand is entire in $d$ with Gaussian decay along $\mathrm i\,\mathfrak{herm}$, so $d=X+\mathrm iY$, $Y\in\mathfrak{herm}$. In the variables $(\mathcal U,Y,\Psi)$, using $\mathcal Qd=0$,

$$
\mathcal Q=\sum\psi_a\,\partial_{\mathcal U_a}+\mathrm i\,(\mathcal QX)\,\partial_Y+\sum d\,\partial_\eta-\sum\overline{\mathcal F}_{ab}\,\partial_{\chi_{ab}},\qquad
\mathcal QX=\sum_a\psi_a\,\frac{\partial X}{\partial\mathcal U_a},
$$

with Wirtinger $\partial_{\mathcal U}$ at fixed $\overline{\mathcal U}$. Every coefficient is independent of the coordinate it differentiates; the integrand decays as in §3 in $\mathcal U$ and $Y$; Berezin integrals of $\partial_\eta(\cdot)$, $\partial_\chi(\cdot)$ vanish. With $\mathcal QS_\kappa=0$:

$$
\int \mathcal Q(\Omega)\,e^{-S_\kappa}=0\qquad\text{for every polynomial }\Omega .
$$

$\Omega=\operatorname{Tr}\eta(n)$; translations and the even permutations $A_5\subset S_5$ of the five steps (transitive on $a$, $\epsilon_{abcde}$ invariant):

$$
\int\operatorname{Tr}d(n)\,e^{-S_\kappa}=\int\operatorname{Tr}X_n\,e^{-S_\kappa}=0
\ \Rightarrow\
\int\Big(\tfrac1N\operatorname{Tr}\mathcal U_a(n)\overline{\mathcal U}_a(n)-1\Big)e^{-S_\kappa}=0 .
$$

$\partial_\kappa S_\kappa=\frac N{2\lambda}\mathcal Q\sum_n\operatorname{Tr}(\eta\,\mathcal O)$; for $\mathcal Q\Omega=0$, e.g. $\Omega$ any product of closed $\overline{\mathcal U}$ loops:

$$
\partial_\kappa\int\Omega\,e^{-S_\kappa}=-\frac N{2\lambda}\int\mathcal Q\Big(\Omega\sum_n\operatorname{Tr}\eta\,\mathcal O\Big)e^{-S_\kappa}=0,\qquad \kappa>0 .
$$

## 5. Finite-cutoff master equation

Gauge ghost $c(n)$; for a field $\Phi$ from $x$ to $y$, $s\Phi=c(x)\Phi-(-1)^{|\Phi|}\Phi\,c(y)$, $s\,c=c\,c$, $\mathcal Q c=0$. On all 27 field types and $c$:

$$
s^2=0,\qquad \mathcal Q^2=0,\qquad s\mathcal Q+\mathcal Qs=0 .
$$

With a constant even ghost $\epsilon$ of ghost number one and $S_{\rm BV}=S_\kappa+\langle\Phi^*,s\Phi\rangle+\epsilon\langle\Phi^*,\mathcal Q\Phi\rangle$,

$$
\tfrac12(S_{\rm BV},S_{\rm BV})=sS_\kappa+\epsilon\,\mathcal QS_\kappa+\tfrac12\langle\Phi^*,(s+\epsilon\mathcal Q)^2\Phi\rangle=0,
\qquad
\Delta_\rho S_{\rm BV}=\operatorname{div}_\rho s+\epsilon\operatorname{div}_\rho\mathcal Q=0 .
$$

$\operatorname{div}_\rho\mathcal Q=0$: each $\mathcal Q\Phi$ is independent of $\Phi$. $\operatorname{div}_\rho s=0$: $\mathrm d^2\mathcal U$ is invariant under $\mathcal U\mapsto G\mathcal UH^{-1}$, $|\det G|=|\det H|=1$; the fermion Berezinian is $\prod_{n,a}\det G(n)^{-N}\det G(n+\hat\mu_a)^{N}\prod_{n,a<b}\det G(n+\hat\mu_a+\hat\mu_b)^{-N}\det G(n)^{N}=1$; adjoint fields and $c$ contribute $\operatorname{tr}\operatorname{ad}c=0$. Hence $\tfrac12(S_{\rm BV},S_{\rm BV})-\hbar\Delta_\rho S_{\rm BV}=0$ exactly, for every $\kappa\ge0$; with the soft $\mu^2$ term of [Catterall–Schaich, §2](https://arxiv.org/abs/1505.03135) instead, $\tfrac12(S_{\rm BV},S_{\rm BV})=\epsilon\,\mathcal QS_{\rm soft}$.

The proof of convergence for all polynomial insertions assumes $\kappa>0$. The undeformed action is $\kappa=0$. Codex's subsequent auxiliary-shift calculation gives a zero periodic partition function also for every $\kappa>0$. [Exact word algebra and numerical identities](exact_q_regulator.py) · [Partition function](partition_function.md)
