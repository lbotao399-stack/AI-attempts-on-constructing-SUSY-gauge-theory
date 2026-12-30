# The linearized gauge block map: stationary metric and interpolation

**Status.** Everything stated in Theorems 1 and 2 is proved below. The proof is self-contained. It uses finite-dimensional quadratic minimization, Cauchy's formula and Fourier series.

**Comparison with the quoted input `in:ch4-linear` (ch04).**

| quoted | proved here |
|---|---|
| odd $L_t\ge3$, indices $\ge4$ changing by at most one, $L_t\ge L_{\min}(J_t)$ | odd $L_t\ge3$, all $J_t\ge1$ with $J_t\le J_{s+1}+(t-s-1)$ for $t\ge s+1$ (implied by changes of at most one). **No lower bound on $L_t$ is needed.** Part (ii) needs $j\ge2$ |
| constants depend on $j$ | constants depend on $j$ **and on the noise parameter $\alpha>0$** of the block kernel, which is fixed once and for all in ch03. They do not depend on any $L_t$, on the number of steps, or on the period |
| $\mathsf H_{\rm g}$ a positive matrix on plaquette functions | $\mathsf H_{\rm g}$ is *diagonal* in the plaquette orientation, with an explicit formula, eq. (12) |
| row sums of $i\le j-2$ differences of $\mathsf A_0$ | $i\le j-1$ |
| $\Psi_{\rm g}$: value and first difference | $\Psi_{\rm g}$: all differences of order $i\le j-1$ |

## 0. What the later text uses

1. ch04, Step 1 of the stationary theorem: row sums $C_jL^{-2}$ of $\Psi_{\rm g}$, exponential decay in coarse units. Covered by Theorem 2(c).
2. ch04, Step 2: $\mathsf H_{\rm g}(0)=1$, and row sums $C_jL^{-3}$ of the first fine differences of $\Psi_{\rm g}$. Theorems 1(b), 2(c).
3. ch04, fluctuation operator: $\mathsf H_{\rm g}\ge c_j$ and decay of $\mathsf H_{\rm g}^{1/2}$, $\mathsf H_{\rm g}$. Theorem 1(b), (c).
4. ch06, bound of $S_{\rm cl}$ from below by the squared curl: Theorem 1(b).
5. ch06, one step of the wave response: principal amplitude $L^{-1}(1+O(q))$, other aliases $O(q^2)$. Theorem 2(b), with $j\ge2$.
6. ch05 (response of the fine field), and ch08: differences of $\mathsf A_0$ up to order $j-2$. Theorem 2(a). See `predictor.md`, part (b).

## 1. Setting

**Lattices and history.** Levels $s=0,\dots,N$. The step $t\to t-1$ has odd ratio $L_t\ge3$ and index $J_t\ge1$. For $s\le u$ put $M_{s,u}=\prod_{t=s+1}^uL_t$. We fix a level $s<N$ and write $L=L_{s+1}$, $j=J_{s+1}$, $M=M_{s,N}$. We assume

```math
J_t\le j+(t-s-1)\qquad(s+1\le t\le N). \tag{1}
```

$C_j,c_j,\kappa_j>0$ denote constants that depend on $j$ and $\alpha$ only. We assume (1) at every level $s$ of the history. Changing $s$ to $s+1$ changes $j$ by at most one, and we take the worse constant.

**Forms.** Links $(x,\mu)$, $a=(a_\mu(x))$, are labelled by their base point. Put $(d_0u)_\mu(x)=u(x+\hat\mu)-u(x)$ and $(d_1a)_{\mu\nu}(x)=(d_0a_\nu)_\mu(x)-(d_0a_\mu)_\nu(x)$. A plaquette function $f_{\mu\nu}=-f_{\nu\mu}$ has $\lVert f\rVert^2=\sum_x\sum_{\mu<\nu}\lvert f_{\mu\nu}(x)\rvert^2$. The colour index plays no role and is omitted. Primes denote operators of the coarse lattice.

**Fourier transform.** $a(x)=\int_{[-\pi,\pi]^4}\frac{dq}{(2\pi)^4}e^{iq\cdot x}a(q)$; on a torus the integral is the normalized sum over the dual torus. Put

```math
d_\mu(q)=e^{iq_\mu}-1,\quad \delta(q)=\sum_\mu\lvert d_\mu(q)\rvert^2=4\sum_\mu\sin^2\tfrac{q_\mu}2,\quad
\eta_K(x)=\frac{\sin(Kx/2)}{K\sin(x/2)},\quad h_K(q)=\prod_\nu\eta_K(q_\nu).
```

For odd $K$, $\eta_K(x)=K^{-1}\sum_{\lvert k\rvert\le(K-1)/2}e^{ikx}$ is a real even trigonometric polynomial with period $2\pi$, and $\eta_{KK'}(x)=\eta_K(K'x) \eta_{K'}(x)$. The aliases of a coarse momentum $p$ are $q_l=(p+2\pi l)/L$, $l\in\lbrace -\frac{L-1}2,\dots,\frac{L-1}2\rbrace ^4$. We write $D_\mu=d_\mu(p)$.

**Complex momenta.** For a function $F$ with real position coefficients, $\bar F$ denotes the analytic function $F(- \cdot)$, which is the complex conjugate of $F$ for real momenta. Likewise $\lvert F\rvert^2$ is read as $F\bar F$ whenever it occurs in a formula that is continued. In bounds, $\lvert\cdot\rvert$ is the modulus.

**Block maps.** The straight average with the weight $\mathsf w$ (law of a sum of $j$ independent uniform points of the centred cube of side $L$) is

```math
(Q_1a)_\mu(y)=\sum_x\mathsf w(x-Ly)\sum_{k=0}^{L-1}a_\mu(x+k\hat\mu).
```

Its symbol is diagonal in $\mu$:

```math
(Q_1a)_\mu(p)=L^{-4}\sum_lQ_\mu(q_l)\,a_\mu(q_l),\qquad Q_\mu=h_L^{\,j}\,s_\mu,\quad s_\mu(q)=\sum_{k=0}^{L-1}e^{ikq_\mu}. \tag{2}
```

Since $s_\mu(q)d_\mu(q)=d_\mu(Lq)$ we have $s_\mu(q_l)d_\mu(q_l)=D_\mu$, and on real momenta $\lvert Q_\mu\rvert^2=L^2h_L^{2j}\eta_L(q_\mu)^2$. The adjoint is $(Q_1^\dagger\zeta)_\mu(q)=\overline{Q_\mu(q)} \zeta_\mu(Lq)$.

The derivative of the predictor at $V=1$ is $Q_r=Q_1+d_0'\varphi$ (`predictor.md`, Lemma A5), where

```math
(\varphi d_0u)(y)=u(Ly)-\sum_x\mathsf w(x-Ly)u(x),\qquad \lvert(\varphi a)(y)\rvert\le C_jL\sup\{\lvert a_e\rvert: e\subset\mathsf D_y\}, \tag{3}
```

and $\mathsf D_y$ is a cube of side at most $(2j+6)L$ centred at $Ly$. So $Q_1d_0u=d_0'(\mathsf w*u)|_{\rm roots}$ and $Q_rd_0u=d_0'(u|_{\rm roots})$.

**Recursion.** $K_N=d_1^\dagger d_1$, the quadratic form of the Wilson action. The form $K_s$ is defined by

```math
\langle b,K_sb\rangle=\inf_a\bigl\{\langle a,K_{s+1}a\rangle+\alpha\lVert b-Q_ra\rVert^2\bigr\}. \tag{4}
```

## 2. Results

**Theorem 1 (metric).** For $s\le N$ there is a function $\mathsf H_{\mu\nu}(p)$ $(\mu\ne\nu)$, real, symmetric in $\mu,\nu$, even in each $p_\rho$, covariant under permutations of the axes and $2\pi$-periodic, such that, with $\mathsf H_{\rm g}$ acting by multiplication with $\mathsf H_{\mu\nu}(p)$ on the component $\mu\nu$:

* (a) $K_s=d_1'^\dagger\mathsf H_{\rm g}d_1'$ on every torus and on $\mathbb Z^4$. So the metrics reproduce each other under (4). The infimum in (4) is the same with $Q_1$ in place of $Q_r$.
* (b) $\mathsf H_{\mu\nu}(0)=1$. With $\Gamma=3400+1720/\alpha$ and $m=(2/\pi)^{8j+2}e^{-0.43j-0.48}$ one has $m \Gamma^{-2}\le\mathsf H_{\mu\nu}(p)\le\frac{\pi^2}4\Gamma m^{-2}$ for real $p$. (For $s=N$, $\mathsf H_{\mu\nu}=1$.)
* (c) $\mathsf H_{\mu\nu}$, $\mathsf H_{\mu\nu}^{-1}$ and $\mathsf H_{\mu\nu}^{\pm1/2}$ are analytic and bounded by $C_j$ for $\lvert\operatorname{Im}p_\rho\rvert\le\kappa_j$. Their position kernels are bounded by $C_je^{-\kappa_j\lvert x-y\rvert}$, with the maximum distance, also on tori with the periodic distance.

**Theorem 2 (stationary interpolation).** Let $j\ge2$ and $s<N$. There are linear maps $\mathsf A_1$ and $\mathsf A_0$ from coarse to fine link fields, commuting with coarse translations, such that $\mathsf A_1b$ minimizes $\langle a,K_{s+1}a\rangle+\alpha\lVert b-Q_1a\rVert^2$, and $\mathsf A_0b$ minimizes the same expression with $Q_r$. They differ by $d_0$ of a function. For both maps, with $\nabla^i$ any product of $i$ forward differences in the fine variable $x$ and with $0\le i\le j-1$:

* (a) $\lvert\nabla^i\mathsf A(x,y)\rvert\le C_jL^{-1-i}e^{-\kappa_j\lvert x/L-y\rvert}$. Hence $\sup_x\sum_ye^{\kappa_j\lvert x/L-y\rvert/2}\lvert\nabla^i\mathsf A(x,y)\rvert\le C_jL^{-1-i}$.
* (b) Write $(\mathsf Ab)(q_l)=L^4\mathsf m_l(p)b(p)$, so that the matrix $\mathsf m_l$ is the amplitude of the alias $l$, for either map. Then $\lvert\mathsf m_0(p)-L^{-1}\rvert\le C_jL^{-1}\lvert p\rvert$ and $\lvert\mathsf m_l(p)\rvert\le C_jL^{-1}\lvert p\rvert^j$ for $l\ne0$, for real $\lvert p_\nu\rvert\le\pi$.
* (c) $d_1\mathsf A_1b=d_1\mathsf A_0b=\Psi_{\rm g}d_1'b$ with a kernel that satisfies $\lvert\nabla^i\Psi_{\rm g}(x,y)\rvert\le C_jL^{-2-i}e^{-\kappa_j\lvert x/L-y\rvert}$.

The minimizer for $Q_r$ is unique up to $a\mapsto a+d_0u$ with $u$ constant on the roots.

## 3. Reduction to the diagonal map $Q_1$

Let $K$ be a nonnegative form that vanishes on gradients. Given $a$, choose $u$ with $(\mathsf w*u)|_{\rm roots}=\varphi a$. Then $Q_1(a+d_0u)=Q_1a+d_0'\varphi a=Q_ra$. Given $a$, choose $v$ with $v|_{\rm roots}=-\varphi a$. Then $Q_r(a+d_0v)=Q_1a+d_0'\varphi a-d_0'\varphi a=Q_1a$. Such $u$ and $v$ exist in $\ell^2$, or on the torus: in momentum space take $u(q_l)=L^4h_L(q_l)^j(\varphi a)(p)/\sum_{l'}h_L(q_{l'})^{2j}$, where the denominator is at least $h_L(q_0)^{2j}\ge(2/\pi)^{8j}$. Since $K$ does not change under $a\mapsto a+d_0u$, the two infima in (4), with $Q_r$ and with $Q_1$, agree. By induction $K_s$ is the form obtained with $Q_1$ in every step. If $a$ minimizes with $Q_1$, then $a+d_0v$ minimizes with $Q_r$.

## 4. One step in closed form

For a vector $d\in\mathbb C^4\setminus\lbrace 0\rbrace$ and positive numbers $g=(g_\mu)$ define a quadratic form on $\mathbb C^4$ by

```math
\mathcal K[g,d](b)=\Bigl(\sum_\rho\frac{\lvert d_\rho\rvert^2}{g_\rho}\Bigr)^{-1}\sum_{\mu<\nu}\frac{\lvert d_\mu b_\nu-d_\nu b_\mu\rvert^2}{g_\mu g_\nu}. \tag{5}
```

**Lemma 1.** (a) $\mathcal K[g,d](b)=\sup\lbrace 2\operatorname{Re}\langle\zeta,b\rangle-\sum_\mu g_\mu\lvert\zeta_\mu\rvert^2: \sum_\mu\bar d_\mu\zeta_\mu=0\rbrace$. (b) The supremum is attained only at $\zeta_\mu=(b_\mu-d_\mu\chi)/g_\mu$, where $\chi=\sum_\rho\bar d_\rho b_\rho g_\rho^{-1}\big/\sum_\rho\lvert d_\rho\rvert^2g_\rho^{-1}$. This $\zeta$ is the image of $b$ under the matrix of the form. (c) If $\sum_\mu\bar d_\mu\xi_\mu=0$ and $b_\mu=g_\mu\xi_\mu+d_\mu u$, then $\zeta=\xi$ and $\mathcal K[g,d](b)=\sum_\mu g_\mu\lvert\xi_\mu\rvert^2$.

*Proof.* The function is strictly concave on the subspace. A point of the subspace is the maximum if and only if $b_\mu-g_\mu\zeta_\mu$ is orthogonal to the subspace, that is, a multiple of $d$. The multiple is fixed by $\sum\bar d_\mu\zeta_\mu=0$. This gives $\zeta$ in (b), and (c). The value is $\sum_\mu g_\mu\lvert\zeta_\mu\rvert^2=\sum_\mu\lvert b_\mu\rvert^2/g_\mu-\lvert\sum_\rho\bar d_\rho b_\rho/g_\rho\rvert^2/\sum_\rho\lvert d_\rho\rvert^2g_\rho^{-1}$. By Lagrange's identity for the vectors $(b_\mu g_\mu^{-1/2})$, $(d_\mu g_\mu^{-1/2})$ it equals (5). The derivative of the supremum with respect to $b$ is the maximizer. $\square$

Define functions $g^{(s)}_\mu$ by

```math
g^{(N)}_\mu(q)=\frac1{\delta(q)},\qquad g^{(s)}_\mu(p)=\frac1\alpha+L^{-4}\sum_l\lvert Q_\mu(q_l)\rvert^2\,g^{(s+1)}_\mu(q_l). \tag{6}
```

They are positive and finite for real $p\notin2\pi\mathbb Z^4$.

**Proposition 1.** For $p\notin2\pi\mathbb Z^4$ the form $K_s$ is multiplication by $\mathcal K[g^{(s)}(p),D(p)]$. With $\zeta=K_s(p)b(p)$, that is $\zeta_\mu=(b_\mu-D_\mu\chi)/g^{(s)}_\mu(p)$, the minimizers of (4) with $Q_1$ are

```math
a_\mu(q_l)=g^{(s+1)}_\mu(q_l)\,\overline{Q_\mu(q_l)}\,\zeta_\mu+d_\mu(q_l)\,u_l,\qquad L^{-4}\sum_lh_L(q_l)^j\,u_l=\chi. \tag{7}
```

*Proof.* For $s=N$: $g=1/\delta$ and (5) is $\sum_{\mu<\nu}\lvert d_\mu b_\nu-d_\nu b_\mu\rvert^2$, the form of $d_1^\dagger d_1$. Let the statement hold at level $s+1$. In momentum space (4) decouples in $p$, and by $\lVert a\rVert^2=\int\frac{dp}{(2\pi)^4}L^{-4}\sum_l\lvert a(q_l)\rvert^2$ we minimize

```math
\mathcal E(a)=L^{-4}\sum_l\mathcal K_{s+1}(q_l)(a_l)+\alpha\lvert b-Q_1a\rvert^2 .
```

Let $\zeta$ satisfy $\sum_\mu\bar D_\mu\zeta_\mu=0$. The vector $\xi_{l,\mu}=\overline{Q_\mu(q_l)}\zeta_\mu$ satisfies $\sum_\mu\overline{d_\mu(q_l)} \xi_{l,\mu}=h_L(q_l)^j\sum_\mu\bar D_\mu\zeta_\mu=0$. By Lemma 1(a) and $\alpha\lvert v\rvert^2\ge2\operatorname{Re}\langle\zeta,v\rangle-\alpha^{-1}\lvert\zeta\rvert^2$,

```math
\mathcal E(a)\ge2\operatorname{Re}\langle\zeta,Q_1a\rangle-L^{-4}\sum_{l,\mu}g^{(s+1)}_\mu(q_l)\lvert Q_\mu(q_l)\rvert^2\lvert\zeta_\mu\rvert^2+2\operatorname{Re}\langle\zeta,b-Q_1a\rangle-\alpha^{-1}\lvert\zeta\rvert^2
=2\operatorname{Re}\langle\zeta,b\rangle-\sum_\mu g^{(s)}_\mu(p)\lvert\zeta_\mu\rvert^2 .
```

The supremum over $\zeta$ is $\mathcal K[g^{(s)},D](b)$, attained at the stated $\zeta$. For this $\zeta$ equality holds if and only if $a_l-g^{(s+1)}(q_l)\xi_l$ is a multiple of $d(q_l)$ for every $l$, and $b-Q_1a=\alpha^{-1}\zeta$. For $a$ of the form (7), $Q_1a=(g^{(s)}_\mu-\alpha^{-1})\zeta_\mu+D_\mu L^{-4}\sum_lh_L^ju_l$, because $Q_\mu(q_l)d_\mu(q_l)=h_L(q_l)^jD_\mu$. With $g^{(s)}_\mu\zeta_\mu=b_\mu-D_\mu\chi$ the second condition is $L^{-4}\sum_lh_L^ju_l=\chi$. $\square$

By (5), $K_s=d_1'^\dagger\mathsf H_{\rm g}d_1'$ with

```math
\mathsf H_{\mu\nu}=\Bigl(g_\mu g_\nu\sum_\rho E_\rho/g_\rho\Bigr)^{-1},\qquad E_\rho=\lvert D_\rho\rvert^2=4\sin^2\tfrac{p_\rho}2,\quad g=g^{(s)}. \tag{8}
```

At $p=0$ (torus) $d_1'b=0$ for constant $b$, and the infimum (4) is $0$: take $a=L^{-1}b$ constant, then $K_{s+1}a=0$ and $Q_1a=b$. This proves Theorem 1(a). The symmetries of $\mathsf H$ are clear from (6), (8), because $\lvert Q_\mu\rvert^2=L^2h_L^{2j}\eta_L(q_\mu)^2$.

The function $g_\mu$ has a pole at $p=0$, and (8) is a quotient of quantities that vanish or diverge there. The next section shows that $\mathsf H$ is nevertheless analytic near $0$.

## 5. Bounds uniform in the number of steps

**Unrolled sums.** For $s\le u\le N$ put $\mathsf F_{s,u}(q)=\prod_{t=s+1}^uh_{L_t}(M_{t,u}q)^{J_t}$. For a set $S\subset\lbrace 1,2,3,4\rbrace$ with at most two elements let

```math
G_S(p)=\sum_r\frac{\mathsf F_{s,N}(q_r)^2\prod_{\nu\in S}\eta_M(q_{r,\nu})^2}{M^2\delta(q_r)},\qquad q_r=\frac{p+2\pi r}M,\quad r_\nu\in\{-\tfrac{M-1}2,\dots,\tfrac{M-1}2\}. \tag{9}
```

Iterating (6), and using $\lvert Q_\mu\rvert^2L^{-4}=L^{-2}h_L^{2j}\eta_L(q_\mu)^2$ and $\eta_{KK'}(x)=\eta_K(K'x)\eta_{K'}(x)$,

```math
g^{(s)}_\mu(p)=G_{\{\mu\}}(p)+\frac1\alpha\Bigl[1+\sum_{u=s+1}^{N-1}M_{s,u}^{-2}\sum_{r}\mathsf F_{s,u}(q)^2\eta_{M_{s,u}}(q_\mu)^2\Big|_{q=(p+2\pi r)/M_{s,u}}\Bigr]. \tag{10}
```

Also, directly from (9), $G^{(s)}_S(p)=L^{-2}\sum_lh_L(q_l)^{2j}\prod_{\nu\in S}\eta_L(q_{l,\nu})^2 G^{(s+1)}_S(q_l)$. The noise terms at different levels are summable because of the factor $M_{s,u}^{-2}$. This factor is the reason for the uniformity.

**Domain.** $\mathcal D=\lbrace p\in\mathbb C^4:\lvert\operatorname{Re}p_\nu\rvert<\pi+\frac12, \lvert\operatorname{Im}p_\nu\rvert<\frac14\rbrace$.

**Lemma 2.** Let $K=M_{s,u}\geq3$, $p\in\mathcal D$, $q_r=(p+2\pi r)/K$ with centred $r$. Then

* (a) $\lvert\eta_K(q_{r,\nu})\rvert\le2$ if $r_\nu=0$, and $\le2/\lvert r_\nu\rvert$ otherwise.
* (b) $\operatorname{Re}K^2\delta(q_r)\ge\frac15\lvert\operatorname{Re}p+2\pi r\rvert^2\geq\lvert r\rvert^2$ for $r\ne0$, with the maximum norm on the right.
* (c) $\lvert\mathsf F_{s,u}(q_r)\rvert\le C_j\prod_\nu(1+\lvert r_\nu\rvert)^{-1}$.
* (d) For real $p\in\mathcal D$: $\eta_K(p_\nu/K)\ge\frac12$, and $\mathsf F_{s,u}(p/K)\ge c_j$. For real $\lvert p_\nu\rvert\le\pi$: $\eta_K(p_\nu/K)\ge2/\pi$ and $\mathsf F_{s,u}(p/K)^2\ge(2/\pi)^{8j}e^{-0.43j-0.48}$, and all $\lvert\eta_K(q_{r,\nu})\rvert\le\min(1,1/\lvert r_\nu\rvert)$.

*Proof.* (a) If $r_\nu=0$, $\eta_K$ is a mean of exponentials $e^{ikq}$ with $\lvert k\rvert\le K/2$, so it is at most $e^{\lvert\operatorname{Im}p_\nu\rvert/2}\le2$. Let $r_\nu\ne0$. The numerator is $\pm\sin(p_\nu/2)$, with modulus at most $\cosh\frac18\le1.01$. Next $\lvert\sin(x+iy)\rvert\ge\lvert\sin x\rvert$, and $\lvert\operatorname{Re}q_{r,\nu}/2\rvert\le(\pi K+\frac12)/2K\le1.66$, where $\lvert\sin x\rvert\ge\frac12\lvert x\rvert$. So the denominator is at least $\frac14\lvert\operatorname{Re}p_\nu+2\pi r_\nu\rvert\ge\frac14(2\pi\lvert r_\nu\rvert-\pi-\frac12)\ge\frac14\cdot2.6\lvert r_\nu\rvert$. The quotient is at most $1.6/\lvert r_\nu\rvert$.

(b) $\operatorname{Re}\sin^2(x+iy)=\sin^2x\cosh^2y-\cos^2x\sinh^2y\ge\sin^2x-\sinh^2y$. For $r_\nu=0$ we have $\lvert\operatorname{Re}q_{r,\nu}/2\rvert\le(\pi+\frac12)/6$, so $\lvert\sin x\rvert\ge\frac12\lvert x\rvert$ holds for all $\nu$. Hence $\operatorname{Re}K^2\delta(q_r)\ge\frac14\lvert\operatorname{Re}p+2\pi r\rvert^2-16K^2\sinh^2(1/8K)$. The last term is at most $0.26$, and $\lvert\operatorname{Re}p+2\pi r\rvert\ge2.6\lvert r\rvert$, so $0.26\le\frac1{20}\lvert\operatorname{Re}p+2\pi r\rvert^2$. Finally $2.6^2/5>1$.

(c) $\prod_{t=s+1}^uh_{L_t}(M_{t,u}q)=h_K(q)$. So $\mathsf F_{s,u}(q)=h_K(q)\prod_th_{L_t}(M_{t,u}q)^{J_t-1}$. As a mean of exponentials, $\lvert h_{L_t}(M_{t,u}q_r)\rvert\le\exp(\frac12M_{t-1,u}\lvert\operatorname{Im}q_r\rvert_1)$, and $M_{t-1,u}/K=1/M_{s,t-1}\le3^{-(t-1-s)}$. By (1) the product is at most $\exp\lbrace \frac12\lvert\operatorname{Im}p\rvert_1\sum_{i\ge0}3^{-i}(j+i)\rbrace \le e^{(3j/2+3/4)/2}$. Estimate $h_K(q_r)$ by (a).

(d) For $0\le x<K\pi/2$, $\sin x/(K\sin(x/K))\ge\sin x/x$. With $x=\lvert p_\nu\rvert/2\le\frac\pi2+\frac14$ this is at least $0.53$, and for $x\le\frac\pi2$ at least $2/\pi$. In $\mathsf F_{s,u}(p/K)$ the factor $t=s+1+i$ has the argument $p/M_{s,t}$, so $\eta_{L_t}(p_\nu/M_{s,t})\ge\sin x/x$ with $x=\lvert p_\nu\rvert/2M_{s,t-1}\le\frac12\lvert p_\nu\rvert3^{-i}$, and $\sin x/x\ge1-x^2/6$. The factor $i=0$ gives the power $J_{s+1}=j$ of the first bound. For $i\ge1$ and $\lvert p_\nu\rvert\le\pi$ the logarithm of the square of the product is at least $-8\sum_{i\ge1}(j+i)\cdot1.03\cdot\frac{\pi^2}{24}9^{-i}\ge-3.39(\frac j8+\frac9{64})$. The case $\lvert p_\nu\rvert\le\pi+\frac12$ is the same with other constants. For real $\lvert p_\nu\rvert\le\pi$ and $r_\nu\ne0$, $\lvert\eta_K(q_{r,\nu})\rvert\le\bigl(K\tfrac2\pi\tfrac{\pi(2\lvert r_\nu\rvert-1)}{2K}\bigr)^{-1}\le1/\lvert r_\nu\rvert$. $\square$

**Splitting off the pole.** Put

```math
\Delta(p)=M^2\delta(p/M)=\sum_\rho e_\rho,\quad e_\rho=4M^2\sin^2\frac{p_\rho}{2M},\qquad
a_S(p)=\mathsf F_{s,N}(p/M)^2\prod_{\nu\in S}\eta_M(p_\nu/M)^2 .
```

For $s=N$ read $M=1$, $\mathsf F=1$. The term $r=0$ of (9) is $a_S/\Delta$. Let $\gamma_S=\Delta G_S$ for $S=\emptyset$ and $\lvert S\rvert=2$, and $\gamma_\mu=\Delta g^{(s)}_\mu$. Then

```math
\gamma_\mu=a_\mu+\Delta B_\mu,\qquad \gamma_\emptyset=a_\emptyset+\Delta B_\emptyset,\qquad\gamma_{\mu\nu}=a_{\mu\nu}+\Delta B_{\mu\nu}, \tag{11}
```

where $B$ contains the terms $r\ne0$ and, for $B_\mu$, the noise. By Lemma 2 all these functions are analytic on $\mathcal D$ and bounded by $C_j$: the sums over $r$ are dominated by $C_j\sum_r\prod_\nu(1+\lvert r_\nu\rvert)^{-2}$, and $\sum_uM_{s,u}^{-2}\le\frac18$. On real points of $\mathcal D$ we have $B\ge0$, $\Delta\ge0$, so $\gamma\ge a\ge c_j$. All $\gamma$ equal $1$ at $p=0$.

**Lemma 3 (cancellation of the zero of $\Delta$).** Let $T=\Delta^{-1}\sum_\rho E_\rho/\gamma_\rho$. Then

```math
T=\frac1{a_\emptyset}\Bigl[1-\sum_\rho\frac{e_\rho B_\rho}{\gamma_\rho}\Bigr],\qquad \mathsf H_{\mu\nu}=\frac1{\gamma_\mu\gamma_\nu T}. \tag{12}
```

*Proof.* $\eta_M(p_\rho/M)^2=\sin^2(p_\rho/2)/(M^2\sin^2(p_\rho/2M))=E_\rho/e_\rho$. So $a_\rho=a_\emptyset E_\rho/e_\rho$ and $E_\rho/\gamma_\rho=(e_\rho/a_\emptyset) a_\rho/\gamma_\rho=(e_\rho/a_\emptyset)(1-\Delta B_\rho/\gamma_\rho)$. Sum over $\rho$ and use $\sum e_\rho=\Delta$. The second formula is (8) with $g=\gamma/\Delta$. $\square$

The first formula shows that $T$ is analytic wherever $a_\emptyset$ and $\gamma_\rho$ do not vanish. On real points of $\mathcal D$, $E_\rho/e_\rho=\eta_M(p_\rho/M)^2\in[\frac14,1]$, so

```math
\frac1{4\max\gamma_\rho}\le T\le\frac1{\min\gamma_\rho}. \tag{13}
```

Thus $a_\emptyset$, all $\gamma$ and $T$ are analytic on $\mathcal D$ and at least $c_j$ at real points. By Cauchy's formula their gradients are bounded by $C_j$ on the smaller domain with $\frac14$ in place of $\frac12$ and $\frac18$ in place of $\frac14$. ($T$ is bounded once the $\gamma_\rho$ and $a_\emptyset$ are bounded below; treat $a_\emptyset,\gamma$ first and then $T$.) So there is $\kappa_j\le\frac18$ such that on

```math
\mathcal D_j=\{\lvert\operatorname{Re}p_\nu\rvert\le\pi+\tfrac14,\ \lvert\operatorname{Im}p_\nu\rvert\le2\kappa_j\}
```

the real parts of $a_\emptyset$, $\gamma_S$, $\gamma_\mu$, $T$ are at least $c_j$. We decrease $\kappa_j$ so that also $\operatorname{Re}(\gamma_\mu\gamma_\nu T)\ge c_j$. This proves that $\mathsf H^{\pm1}$ and $\mathsf H^{\pm1/2}$ are analytic and bounded on $\mathcal D_j$. They are $2\pi$-periodic, so they are analytic and bounded on the whole strip.

*Proof of Theorem 1(b), (c).* At $p=0$, $\gamma=1$, $a_\emptyset=1$, $e_\rho=0$, so $\mathsf H=1$. For real $\lvert p_\nu\rvert\le\pi$ use the last sentence of Lemma 2(d). The other factors of $\mathsf F$ are at most one, so $\sum_r\mathsf F^2\eta^2\le(1+2\zeta(2))^4\le339$. For $r\ne0$, $M^2\delta(q_r)\ge\frac4{\pi^2}\lvert p+2\pi r\rvert^2\ge4$. Therefore $B_\mu\le\frac{339}4+\frac1\alpha(1+\frac{339}8)$, and since $\Delta\le\lvert p\rvert^2\le4\pi^2$ and $a_\mu\le1$,

```math
m\le a_\mu\le\gamma_\mu\le1+4\pi^2B_\mu\le3400+\frac{1720}\alpha=\Gamma .
```

As $\frac4{\pi^2}\le E_\rho/e_\rho\le1$ we have $\frac4{\pi^2\Gamma}\le T\le\frac1m$, and (12) gives the bounds of (b). For (c) shift the contour of $\int\frac{dp}{(2\pi)^4}e^{ip\cdot z}\mathsf H(p)$ to $\operatorname{Im}p_\nu=\kappa_j\operatorname{sign}z_\nu$. On a torus the kernel is the sum over the periods, which is bounded by the same exponential with another constant. $\square$

## 6. The interpolation $\mathsf A_1$

Superscript $\rm f$ denotes the functions of level $s+1$: $g^{\rm f}_\mu=g^{(s+1)}_\mu$, $G^{\rm f}_S=G^{(s+1)}_S$. Functions without superscript belong to level $s$. In (7) the function $u_l$ is free up to one condition. We choose

```math
u_l=V_l\,\chi,\qquad V_l=\frac{L^2\,h_L(q_l)^j\,G^{\rm f}_\emptyset(q_l)}{G_\emptyset(p)} . \tag{14}
```

The condition $L^{-4}\sum_lh_L^jV_l=1$ is the recursion of $G_\emptyset$. Put $R_{\mu,l}=g^{\rm f}_\mu(q_l)\overline{Q_\mu(q_l)}/g_\mu(p)$. Then (7) reads $a_\mu(q_l)=R_{\mu,l}(b_\mu-D_\mu\chi)+d_\mu(q_l)V_l\chi$. By the definition of $T$, $\chi=\omega/(\Delta T)$ with $\omega=\sum_\rho\bar D_\rho b_\rho/\gamma_\rho$. Hence

```math
(\mathsf A_1b)_\mu(q_l)=R_{\mu,l}\,b_\mu-\Theta_{\mu,l}\,\frac{\omega}{T},\qquad \Theta_{\mu,l}=\frac{R_{\mu,l}D_\mu-V_l\,d_\mu(q_l)}{\Delta}. \tag{15}
```

$\chi$ has a pole at $p=0$. The point is that $\Theta$ does not.

**Lemma 4.** For $l\ne0$

```math
R_{\mu,l}=\Delta\frac{g^{\rm f}_\mu(q_l)\overline{Q_\mu(q_l)}}{\gamma_\mu},\qquad
\Theta_{\mu,l}=\frac{g^{\rm f}_\mu(q_l)\overline{Q_\mu(q_l)}D_\mu}{\gamma_\mu}-\frac{L^2h_L(q_l)^jG^{\rm f}_\emptyset(q_l)d_\mu(q_l)}{\gamma_\emptyset}. \tag{16}
```

For $l=0$, with $B'_\mu=\frac1\alpha+L^{-4}\sum_{l\ne0}\lvert Q_\mu(q_l)\rvert^2g^{\rm f}_\mu(q_l)$ and $B'_\emptyset=L^{-2}\sum_{l\ne0}h_L(q_l)^{2j}G^{\rm f}_\emptyset(q_l)$,

```math
R_{\mu,0}=\frac{L^4}{Q_\mu(q_0)}\Bigl(1-\frac{\Delta B'_\mu}{\gamma_\mu}\Bigr),\qquad
\Theta_{\mu,0}=\frac{L^4d_\mu(q_0)}{h_L(q_0)^j}\Bigl(\frac{B'_\emptyset}{\gamma_\emptyset}-\frac{B'_\mu}{\gamma_\mu}\Bigr). \tag{17}
```

*Proof.* (16) is the definition with $g=\gamma/\Delta$, $G=\gamma/\Delta$. For $l=0$, (6) gives $L^{-4}Q_\mu\bar Q_\mu(q_0)g^{\rm f}_\mu(q_0)=g_\mu-B'_\mu$, so $R_{\mu,0}=L^4(g_\mu-B'_\mu)/(Q_\mu(q_0)g_\mu)$. In the same way $V_0=L^4h_L(q_0)^{-j}(1-\Delta B'_\emptyset/\gamma_\emptyset)$. Since $D_\mu/Q_\mu(q_0)=d_\mu(q_0)/h_L(q_0)^j$, the leading terms of $R_{\mu,0}D_\mu$ and $V_0d_\mu(q_0)$ cancel. $\square$

**Lemma 5.** On $\mathcal D_j$ (after decreasing $\kappa_j$) all functions in (16), (17) are analytic, and with $\langle l\rangle=1+\lvert l\rvert$, $\pi_l=\prod_\nu(1+\lvert l_\nu\rvert)^{-j}$

```math
\lvert R_{\mu,l}\rvert\le C_jL^3\langle l\rangle^{-2}\pi_l,\qquad \lvert\Theta_{\mu,l}\rvert\le C_jL^3\langle l\rangle^{-1}\pi_l,\qquad \lvert d_\mu(q_l)\rvert\le C\langle l\rangle/L. \tag{18}
```

*Proof.* Lemma 2 with $K=L$ and $u=s+1$ gives $\lvert h_L(q_l)^j\rvert\le C_j\pi_l$, and $\lvert s_\mu(q_l)\rvert=L\lvert\eta_L(q_{l,\mu})\rvert e^{O(1)}\le CL$. So $\lvert Q_\mu(q_l)\rvert\le C_jL\pi_l$. Near the real zone $\lvert h_L(q_0)\rvert\ge c$ and $\lvert s_\mu(q_0)\rvert\ge cL$, by Lemma 2(d) and the gradient argument of §5. For $l\ne0$ write $g^{\rm f}_\mu(q_l)=\gamma^{\rm f}_\mu(q_l)/\Delta^{\rm f}(q_l)$. The point $q_l$ satisfies $\lvert\operatorname{Re}q_{l,\nu}\rvert\le\pi+\frac1{4L}$ and $\lvert\operatorname{Im}q_{l,\nu}\rvert\le2\kappa_j/L$, so it lies in $\mathcal D$ and $\lvert\gamma^{\rm f}(q_l)\rvert\le C_j$. Moreover $\Delta^{\rm f}(q_l)=M_{s+1,N}^2\delta(q_l/M_{s+1,N})=L^{-2}M^2\delta((p+2\pi l)/M)$. By Lemma 2(b) its modulus is at least $L^{-2}\lvert l\rvert^2$. Hence $\lvert g^{\rm f}_\mu(q_l)\rvert+\lvert G^{\rm f}_\emptyset(q_l)\rvert\le C_jL^2\lvert l\rvert^{-2}$ for $l\ne0$. This gives $\lvert B'_\mu\rvert,\lvert B'_\emptyset\rvert\le C_j$. Insert these bounds in (16), (17). $\square$

*Proof of Theorem 2(a) for $\mathsf A_1$.* The kernel is

```math
\nabla^i\mathsf A_1(x,y)=\int\frac{dp}{(2\pi)^4}e^{-ip\cdot y}\,\Sigma_x(p),\qquad \Sigma_x(p)=L^{-4}\sum_le^{iq_l\cdot x}\prod_{k=1}^id_{\nu_k}(q_l)\,\mathcal A_l(p),
```

where $\mathcal A_l(p)$ is the matrix of (15). By (7) and (14), $\mathcal A_l(p)$ is one and the same meromorphic function of $(q_l,p)$ for all $l$, with period $2\pi$ in all variables. The substitution $p\mapsto p+2\pi e_\nu$ permutes the $q_l$ modulo $2\pi$, so $\Sigma_x$ is $2\pi$-periodic. It is analytic near $\lvert\operatorname{Re}p_\nu\rvert\le\pi$ in the strip $\lvert\operatorname{Im}p_\nu\rvert\leq2\kappa_j$, by Lemma 5 and the lower bounds for $T,\gamma$, hence in the whole strip. Write $x=Ly_0+z$ with $\lvert z_\nu\rvert\le L/2$. Then $e^{iq_l\cdot x}=e^{ip\cdot y_0}e^{iq_l\cdot z}$ and $\lvert e^{iq_l\cdot z}\rvert\le e^{4\kappa_j}$. By (18)

```math
\lvert e^{-ip\cdot y_0}\Sigma_x(p)\rvert\le C_jL^{-1-i}\sum_l\langle l\rangle^{i-1}\prod_\nu(1+\lvert l_\nu\rvert)^{-j}\le C'_jL^{-1-i}.
```

The sum converges for $j\ge2$, $i\le j-1$: for $i\ge1$ bound $\langle l\rangle^{i-1}$ by $C\sum_\nu(1+\lvert l_\nu\rvert)^{i-1}$; the exponents in one variable are then at most $i-1-j\le-2$. Shifting the contour gives $\lvert\nabla^i\mathsf A_1(x,y)\rvert\le C_jL^{-1-i}e^{-\kappa_j\lvert y_0-y\rvert}$, up to the name of $\kappa_j$. $\square$

*Proof of Theorem 2(b) for $\mathsf A_1$.* Here $\mathsf m_l=L^{-4}\mathcal A_l$. At $p=0$, $R_{\mu,0}=L^4/Q_\mu(0)=L^3$, and $\omega=0$. $L^{-3}\mathcal A_0$ is analytic and bounded by $C_j$ near the real zone, so its difference from its value at $0$ is at most $C_j\lvert p\rvert$. For $l\ne0$ some $l_\nu\ne0$, and by $\sin(Lq_{l,\nu}/2)=\pm\sin(p_\nu/2)$ we have $\lvert h_L(q_l)\rvert\le C\lvert p\rvert$. Every term of (16) contains $h_L(q_l)^j$, and $R_{\mu,l}$ contains $\Delta$, while $\omega=O(\lvert p\rvert)$. The bound follows, even with $\lvert p\rvert^{j+1}$. $\square$

## 7. The curvature

Let $f=d_1'b$, $f_{\rho\nu}=D_\rho b_\nu-D_\nu b_\rho$. The form (5) gives $\zeta_\nu=\sum_\rho\bar D_\rho\mathsf H_{\rho\nu}f_{\rho\nu}$, and by (12), with $\gamma=\Delta g$,

```math
g^{\rm f}_\nu(q_l)\overline{Q_\nu(q_l)}\,\zeta_\nu=R_{\nu,l}\,g_\nu\zeta_\nu=\frac{R_{\nu,l}}{\Delta T}\sum_\rho\frac{\bar D_\rho}{\gamma_\rho}f_{\rho\nu}.
```

So $(d_1\mathsf A_1b)_{\mu\nu}(q_l)=(\Delta T)^{-1}\sum_\rho\bar D_\rho\gamma_\rho^{-1}[R_{\nu,l}d_\mu(q_l)f_{\rho\nu}-R_{\mu,l}d_\nu(q_l)f_{\rho\mu}]$. This has a pole at $p=0$ for $l=0$. We remove it with the closedness of $f$, which reads $D_\rho f_{\mu\nu}-D_\mu f_{\rho\nu}+D_\nu f_{\rho\mu}=0$. Multiply this by $\bar D_\rho/\gamma_\rho$, sum over $\rho$, and note $\sum_\rho E_\rho/\gamma_\rho=\Delta T$. For any number $W$ we obtain

```math
0=Wf_{\mu\nu}+\frac1{\Delta T}\sum_\rho\frac{\bar D_\rho}{\gamma_\rho}\bigl[-WD_\mu f_{\rho\nu}+WD_\nu f_{\rho\mu}\bigr].
```

Add this with

```math
W_{\mu\nu,l}=\frac{\overline{Q_{\mu\nu}(q_l)}\,G^{\rm f}_{\{\mu,\nu\}}(q_l)}{L^2\,G_{\{\mu,\nu\}}(p)},\qquad Q_{\mu\nu}=h_L^{\,j}s_\mu s_\nu . \tag{19}
```

The result is

```math
(d_1\mathsf A_1b)_{\mu\nu}(q_l)=W_{\mu\nu,l}f_{\mu\nu}+\frac1T\sum_\rho\frac{\bar D_\rho}{\gamma_\rho}\bigl[Y_{\nu\mu,l}f_{\rho\nu}-Y_{\mu\nu,l}f_{\rho\mu}\bigr],\quad Y_{\nu\mu,l}=\frac{R_{\nu,l}d_\mu(q_l)-W_{\mu\nu,l}D_\mu}\Delta. \tag{20}
```

This formula, used for all $f$, defines $\Psi_{\rm g}$.

**Lemma 6.** For $l\ne0$, $Y_{\nu\mu,l}=\dfrac{g^{\rm f}_\nu(q_l)\overline{Q_\nu(q_l)}d_\mu(q_l)}{\gamma_\nu}-\dfrac{\overline{Q_{\mu\nu}(q_l)}G^{\rm f}_{\lbrace \mu,\nu\rbrace }(q_l)D_\mu}{L^2\gamma_{\mu\nu}}$. For $l=0$, with $B'_{\mu\nu}=L^{-6}\sum_{l\ne0}\lvert Q_{\mu\nu}(q_l)\rvert^2G^{\rm f}_{\lbrace \mu,\nu\rbrace }(q_l)$,

```math
W_{\mu\nu,0}=\frac{L^4}{Q_{\mu\nu}(q_0)}\Bigl(1-\frac{\Delta B'_{\mu\nu}}{\gamma_{\mu\nu}}\Bigr),\qquad Y_{\nu\mu,0}=\frac{L^4D_\mu}{Q_{\mu\nu}(q_0)}\Bigl(\frac{B'_{\mu\nu}}{\gamma_{\mu\nu}}-\frac{B'_\nu}{\gamma_\nu}\Bigr).
```

These functions are analytic on $\mathcal D_j$, and $\lvert W_{\mu\nu,l}\rvert\le C_jL^2\langle l\rangle^{-2}\pi_l$, $\lvert Y_{\nu\mu,l}\rvert\le C_jL^2\langle l\rangle^{-1}\pi_l$.

*Proof.* The case $l\ne0$ is the definition. Since $\lvert Q_{\mu\nu}\rvert^2=L^4h_L^{2j}\eta_L(q_\mu)^2\eta_L(q_\nu)^2$, the recursion of $G_S$ is $G_{\lbrace \mu,\nu\rbrace }(p)=L^{-6}\sum_l\lvert Q_{\mu\nu}(q_l)\rvert^2G^{\rm f}_{\lbrace \mu,\nu\rbrace }(q_l)$. This gives $W_{\mu\nu,0}$. Since $d_\mu(q_0)=D_\mu/s_\mu(q_0)$, the leading term of $R_{\nu,0}d_\mu(q_0)$ is $L^4D_\mu/(s_\mu Q_\nu)=L^4D_\mu/Q_{\mu\nu}$, and it cancels that of $W_{\mu\nu,0}D_\mu$. The bounds follow as in Lemma 5 from $\lvert Q_{\mu\nu}(q_l)\rvert\le C_jL^2\pi_l$, $\lvert Q_{\mu\nu}(q_0)\rvert\ge c_jL^2$ and $\lvert G^{\rm f}_{\lbrace \mu,\nu\rbrace }(q_l)\rvert\le C_jL^2\lvert l\rvert^{-2}$. $\square$

The amplitudes of $\Psi_{\rm g}$ are, with the factor $L^{-4}$ of the inverse transform, at most $C_jL^{-2}\langle l\rangle^{-1}\pi_l$. Each fine difference costs $C\langle l\rangle/L$. They are again one function of $(q_l,p)$ for all $l$. The argument at the end of §6 gives Theorem 2(c).

## 8. The interpolation $\mathsf A_0$ for the predictor

Put $U_l(p)=h_L(q_l)^{2j}\big/\sum_{l'}h_L(q_{l'})^{2j}$ and

```math
\mathsf A_0b=\mathsf A_1b-d_0\,\mathcal U\varphi\mathsf A_1b,\qquad(\mathcal U\beta)(q_l)=L^4U_l(p)\beta(p).
```

Since $\sum_lU_l=1$, $(\mathcal U\beta)(Ly)=\beta(y)$. So by §3 $\mathsf A_0b$ minimizes with $Q_r$. The denominator of $U_l$ is $2\pi$-periodic, bounded by $C_j$ on the strip and at least $2^{-8j}$ at real points of $\mathcal D$. So $\lvert U_l\rvert\le C_j\prod_\nu(1+\lvert l_\nu\rvert)^{-2j}$ on a strip of width depending on $j$. For $i\le j-1$ and $j\ge2$ we have $i+1-2j\le-j\le-2$, so the sums over $l$ with $i+1$ factors $d(q_l)$ converge, and as in §6

```math
\lvert\nabla^id_0\,\mathcal U(x,y)\rvert\le C_jL^{-1-i}e^{-\kappa_j\lvert x/L-y\rvert}.
```

By (3) and (a) for $\mathsf A_1$, the kernel of $\varphi\mathsf A_1$ is at most $C_jL\cdot C_jL^{-1}e^{-\kappa_j\lvert y-y'\rvert}$, because $\varphi$ reads only $\mathsf D_y$, which has diameter $C_j$ in coarse units. Composition gives (a) for $\mathsf A_0$ with a slightly smaller $\kappa_j$. For (b): the correction at the alias $l$ is $-d(q_l)U_l(p)$ times the symbol of $\varphi\mathsf A_1$, which is bounded by $C_j$. At $l=0$ it is at most $C_jL^{-1}\lvert p\rvert$ since $\lvert d(q_0)\rvert\le\lvert p\rvert/L$. At $l\ne0$ it contains $h_L(q_l)^{2j}$, and $\lvert h_L(q_l)\rvert^{2j}\le C_j\lvert p\rvert^{2j}\prod_\nu(1+\lvert l_\nu\rvert)^{-j}$, which also compensates $\lvert d(q_l)\rvert\le C\langle l\rangle/L$. (c) is unchanged because $d_1d_0=0$.

*Uniqueness.* The difference $a$ of two minimizers satisfies $\langle a,K_{s+1}a\rangle=0$ and $Q_ra=0$. By Theorem 1(b) $d_1a=0$. On $\mathbb Z^4$, $a=d_0u$, and $Q_ra=d_0'(u|_{\rm roots})=0$. On a torus $a=d_0u+c$ with a constant field $c$, and $0=Q_ra=d_0'(\dots)+Lc$; the average over the torus gives $c=0$. $\square$

**Bounded fields.** The Euler equation $K_{s+1}\mathsf A_0=\alpha Q_r^\dagger(1-Q_r\mathsf A_0)$ is an identity between exponentially decaying kernels. So it holds on bounded, and on polynomially growing, coarse fields $b$ on $\mathbb Z^4$, where no minimum need exist. This form is used in `predictor.md`.

On a torus of side $n$ all kernels are the periodizations of those on $\mathbb Z^4$, since they are given by the same symbols at the discrete momenta. At $p=0$ the analytic symbols have the values $\mathcal A_0=L^3$, $\mathcal A_l=0$ $(l\ne0)$ up to a gradient that vanishes there. This is the minimizer $a=L^{-1}b$ found in §4.

## 9. Numerical checks

Python scripts (four dimensions, double precision) tested the algebra. (i) $K_s$ from (8) was compared with a direct solution of the normal equations of (4) over all $4L^4$ unknowns, for $L=3$ and for two steps $3,3$, with $J=(4),(4,5),(5,4)$ and several $\alpha$: agreement to $2\cdot10^{-11}$ or better. (ii) For random $b$ and $p$ (also $\lvert p\rvert\sim10^{-3}$), (15)–(17) satisfies $K_{s+1}\mathsf A_1b=Q_1^\dagger K_sb$, $\alpha(b-Q_1\mathsf A_1b)=K_sb$, and (20) equals $d_1\mathsf A_1b$, all to $10^{-10}$ or better. (iii) The sums $L^{1+i}\sum_l\lvert\cdot\rvert$ of §6, §7 for $i\le3$, $j=6$ increase slowly and saturate for $L=3,5,9$ (for $i=0$: $197,287,332$ for $\mathsf A_1$), and two-step histories stay in the same range. (iv) $\mathsf H$ at sampled real momenta lies in $[0.06,0.5]$ away from $p=0$ for $\alpha=1$, and $\mathsf H(p)\to1$ as $p\to0$. (v) The constants of Lemma 2 were sampled for $K\le81$. The explicit constants $m,\Gamma$ of Theorem 1(b) are far from optimal. These checks are not part of the proof.
