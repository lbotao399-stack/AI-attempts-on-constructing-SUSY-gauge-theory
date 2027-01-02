# The free gluino filter: projections and open ends, uniformly in the level

**Status.** Theorems 1–3 and Proposition 4 are proved below. The proof is self-contained. It uses Cauchy's formula, Fourier series and elementary estimates. Nothing is taken from a manuscript of November 2026. The method is that of the article, Proposition `prop:filter` and Lemma `lem:gauss-ends`, with all domains and constants written out.

| quoted fact | proved here | remarks |
|---|---|---|
| (F1) of `filled-states.md`, §5 | Theorem 2(a) | explicit constants. $t_l$ is real for real $p$ only |
| (F2) | Theorem 1(a), (b), (d) | any number of steps |
| (F3) | Theorem 1(e), Theorem 2(b), (c) | |
| slope and residue at $p=0$ (used in §9 of `filled-states.md`) | Theorem 1(c) | the error of the residue is $O(\lvert p\rvert)$, the article states $O(1)$ |
| open ends, (5.1) there, (0.8) in (I3) of `limits.md`, `eq:gauss-position` | Theorem 3(a), (b) | all orders $0\le i\le j-2$ |
| (I3): behaviour of the aliases at $p=0$, action on polynomials | Theorem 3(c), (d) | |
| homotopy of `prop:curved`(i) (rank) | Proposition 4 | the residue modulo 4 is the index theorem of the article |
| (I3): pair number $\mathsf Q$, ends in a curved field | **not here** | see §9 |

**Hypotheses on the history.** All $L_t$ are odd and at least $3$. All indices are at least $2$. Towards finer levels the index grows by at most one per step, see (1). **No lower bound on $L_t$ is needed**, and $L_t$ need not be a function of the index.

**Contents.** 1 Setting. 2 Results. 3 The one-particle symbol. 4 The filter. 5 The projection. 6 One step. 7 The open ends. 8 The rank. 9 Use and open points. 10 Numerical test. 11 Points for a referee.

## 1. Setting

**Lattices and history.** Levels are $s=0,\dots,N$, with $N$ the finest. The step $t\to t-1$ has the ratio $L_t$ and the index $J_t$, and $m_t=J_t-1$ is the number of uniform averages in the gluino block. For $s\le u$ put $M_{s,u}=\prod_{t=s+1}^uL_t$. Let $s\le N$ and let $j\ge2$ be an integer. The history above $s$ *has class $j$* if

```math
L_t\ge3\ \text{odd},\qquad 2\le J_t\le j+(t-s-1)\qquad(s+1\le t\le N). \tag{1}
```

For $s=N$ this is empty. If $J_{s+1}=j$ and $J_{t+1}\le J_t+1$ for all $t$, then (1) holds. Indices may also decrease. If the history above $s$ has class $j$, the history above $s+1$ has class $j+1$, by (1) itself. The schedule of the article, $J_0\ge6$, $J_{t+1}-J_t\in\{0,1\}$, satisfies (1) at every level with $j=J_{s+1}$.

**Constants.** $C,c$ are absolute. $C_j,c_j,\kappa_j,\rho_j>0$ depend on $j$ only. In particular they do not depend on the $L_t$, on $N-s$ or on the period. They may change from line to line; $\kappa_j$ is decreased finitely many times. (The Wilson parameter is fixed, as in the article. There is no further overlap parameter.)

**Spin.** $\gamma^\mu$ are Hermitian with $\lbrace\gamma^\mu,\gamma^\nu\rbrace=2\delta^{\mu\nu}$, $\gamma_5$ is diagonal, $P_\pm=\frac12(1\pm\gamma_5)$. The real matrix $\mathcal J$ commutes with $\gamma_5$ and satisfies $\mathcal J\,\overline{\gamma^\mu}=\gamma^\mu\mathcal J$. For $v\in\mathbb C^4$ let $\gamma\cdot v=\sum_\mu\gamma^\mu v_\mu$ and $v\cdot v=\sum v_\mu^2$ (bilinear). So $(\gamma\cdot v)^2=v\cdot v$ and $\lVert\gamma\cdot v\rVert\le2\lvert v\rvert$. Colour plays no role at $U=1$ and is omitted.

**Norms of momenta.** $\lvert p\rvert$ is the Euclidean norm. For alias numbers $l,r\in\mathbb Z^4$ and for positions, $\lvert\cdot\rvert$ is the maximum norm. Put $\langle l\rangle=1+\lvert l\rvert$.

**The free Wilson matrix.** Let

```math
k(q)=-1+\sum_\mu(1-\cos q_\mu),\quad \omega(q)=\Bigl(k^2+\sum_\mu\sin^2q_\mu\Bigr)^{1/2},\quad E=\omega+k,\quad \mathsf w(q)=\frac{\sin q}{E(q)},
```

with $\sin q=(\sin q_\mu)_\mu$. The free matrix is $H(q)=\gamma_5(k+i\gamma\cdot\sin q)$, with $H^2=\omega^2$.

**The block map.** $(S\lambda)(y)=L^{3/2}\sum_z\mathsf w_m(z)\lambda(Ly+z)$, where $L=L_{s+1}$, $m=m_{s+1}$ and $\mathsf w_m$ is the law of the sum of $m$ independent uniform points of the centred cube of side $L$. For odd $K$ let

```math
\eta_K(x)=\frac{\sin(Kx/2)}{K\sin(x/2)}=\frac1K\sum_{\lvert k\rvert\le(K-1)/2}e^{ikx},\qquad h_K(q)=\prod_\mu\eta_K(q_\mu).
```

$\eta_K$ is even and $2\pi$-periodic, because $K$ is odd, and $\eta_{KK'}(x)=\eta_K(K'x)\,\eta_{K'}(x)$. The aliases of a coarse momentum $p$ are $q_l=(p+2\pi l)/L$ with centred $l$, that is $\lvert l_\mu\rvert\le\frac{L-1}2$. With plane waves normalized on both lattices, $S$ multiplies the alias $l$ by

```math
t_l(p)=L^{3/2}L^{-2}h_L(q_l)^m=L^{-1/2}h_L(q_l)^m . \tag{2}
```

**The vectors $v_s$.** Put $v_N=\mathsf w$ and, for real $p\notin2\pi\mathbb Z^4$,

```math
v_s(p)=\sum_lt_l(p)^2\,v_{s+1}(q_l). \tag{3}
```

Let $M=M_{s,N}$, $q_r=(p+2\pi r)/M$ with centred $r$, and $\mathsf H_s(q)=\prod_{t=s+1}^Nh_{L_t}(M_{t,N}q)^{m_t}$. Then

```math
v_s(p)=\frac1M\sum_r\mathsf H_s(q_r)^2\,\mathsf w(q_r). \tag{4}
```

*Proof of (4).* For $s=N$ this is the definition. Let it hold at $s+1$ and write $M'=M_{s+1,N}$. The fine aliases of $q_l$ are $(q_l+2\pi r')/M'=(p+2\pi(l+Lr'))/M$. The numbers $l+Lr'$ run once through $(\mathbb Z/M)^4$. At such a point $h_L(M'q)=h_L(q_l)$ by periodicity, and $\mathsf H_s(q)=h_L(M'q)^{m}\mathsf H_{s+1}(q)$. All functions are $2\pi$-periodic, so representatives do not matter. $\square$

**The projections.** For $v\in\mathbb R^4$ the orthogonal projection onto the graph $\lbrace f-i\gamma\cdot v f:f\in\operatorname{ran}P_+\rbrace$ is

```math
P[v]=P_-+\frac{\gamma_5}{1+v\cdot v}+\frac{i\gamma_5\,\gamma\cdot v}{1+v\cdot v} . \tag{5}
```

Indeed, let $\mathsf X=-i\gamma\cdot v$ on $\operatorname{ran}P_+$. Then $\mathsf X^\dagger=i\gamma\cdot v$ on $\operatorname{ran}P_-$ and $\mathsf X^\dagger\mathsf X=\lvert v\rvert^2$. The projection onto the graph has the blocks $(1+\lvert v\rvert^2)^{-1}\left(\begin{smallmatrix}1&\mathsf X^\dagger\\\mathsf X&\mathsf X\mathsf X^\dagger\end{smallmatrix}\right)$, and this is (5). Define $P_s(p)=P[v_s(p)]$ and $\mathsf X_s(p)=-i\gamma\cdot v_s(p)$.

For $s=N$: $1+\mathsf w\cdot\mathsf w=1+(\omega^2-k^2)/E^2=2\omega/E$. So (5) gives $P_N=\frac12+\frac12\gamma_5(k+i\gamma\cdot\sin q)/\omega=\frac12(1+\operatorname{sgn}H)$, the projection of the free Wilson matrix.

## 2. Results

**Theorem 1 (projections).** Let the history above $s$ have class $j$. There are $\kappa_j,\rho_j,C_j$ with the following properties.

* (a) $P_s$ extends from real $p\notin2\pi\mathbb Z^4$ to an analytic, $2\pi$-periodic function on $\lvert\operatorname{Im}p_\mu\rvert\le2\kappa_j$, with $\lVert P_s(p)\rVert\le C_j$. For real $p$ it is an orthogonal projection of rank two.
* (b) $\mathcal J\,\overline{P_s(-\bar p)}=P_s(p)\,\mathcal J$. So the position kernel commutes with $u\mapsto\mathcal J\bar u$ (it is quaternionic).
* (c) $P_s(0)=P_-$, $\partial_\mu P_s(0)=\frac i2\gamma_5\gamma^\mu$, and $\lVert P_s(p)-P_--\frac i2\gamma_5\gamma\cdot p\rVert\le C_j\lvert p\rvert^2$ in the strip near $0$. For real $0<\lvert p\rvert\le\rho_j$ one has $\lvert v_s(p)-2p/\lvert p\rvert^2\rvert\le C_j\lvert p\rvert$.
* (d) $\lVert P_s(x,y)\rVert\le C_je^{-2\kappa_j\lvert x-y\rvert}$ on $\mathbb Z^4$. On a torus with periodic or antiperiodic conditions $\lVert P_s(x,y)\rVert\le C_je^{-\kappa_j\lvert x-y\rvert}$ with the periodic distance.
* (e) For real $p\notin2\pi\mathbb Z^4$, $\operatorname{ran}P_s(p)$ is the graph of $\mathsf X_s(p)$ over $\operatorname{ran}P_+$, and $\mathsf X_s^\dagger\mathsf X_s=\lvert v_s\rvert^2$. For real $0\neq p$, $\lvert p_\mu\rvert\le\pi$: $\lVert\mathsf X_s(p)\rVert\le C_j/\lvert p\rvert$.

**Theorem 2 (one step).** Let $s<N$, let the history above $s$ have class $j$, and let $j=J_{s+1}$, $m=j-1$, $L=L_{s+1}$. For $\lvert\operatorname{Re}p_\mu\rvert\le\pi$, $\lvert\operatorname{Im}p_\mu\rvert\le2\kappa_j$ and centred $l$:

* (a) $t_l$ is analytic, real for real $p$, $\lvert t_0\rvert\ge2^{-4m}L^{-1/2}$ and $\lvert t_l\rvert\le4^{4m}L^{-1/2}\prod_\mu(1+\lvert l_\mu\rvert)^{-m}$.
* (b) $\lVert\mathsf X_{s+1}(q_l)\rVert\le C_jL/\lvert l\rvert$ for $l\ne0$, and $\mathsf X_{s+1}(q_l)$ is analytic there.
* (c) $\mathsf X_s(p)=\sum_lt_l^2\mathsf X_{s+1}(q_l)$, and $\sum_{l\ne0}\lvert t_l\rvert^2\lVert\mathsf X_{s+1}(q_l)\rVert\le C_j$.

For the open ends put, at real $p\notin2\pi\mathbb Z^4$,

```math
\mathsf E_{-,l}(p)=t_l\,(1-i\gamma\cdot v_{s+1}(q_l))\,P_+\,P_s(p),\qquad
\mathsf E_{+,l}(p)=t_l\,(1-i\gamma\cdot v_{s+1}(q_l))\,P_-\,(1-P_s(p)). \tag{6}
```

On $z\in\operatorname{ran}P_s$ the first is $t_l(z_+,\mathsf X(q_l)z_+)$. On $z\in\ker P_s$ the second is $t_l(-\mathsf X(q_l)^\dagger z_-,z_-)$. These are the ends $E_hP'$, $E_p(1-P')$ of Lemma 5.2 of `filled-states.md`, and `eq:gauss-ends` of the article. Their kernels are

```math
\mathsf E_\pm(x,y)=L^{-2}\int_{[-\pi,\pi]^4}\frac{dp}{(2\pi)^4}\,e^{-ip\cdot y}\sum_le^{iq_l\cdot x}\,\mathsf E_{\pm,l}(p). \tag{7}
```

**Theorem 3 (open ends).** Under the hypotheses of Theorem 2:

* (a) $\mathsf E_{\pm,l}$ is analytic for $p$ near the set $\lvert\operatorname{Re}p_\mu\rvert\le\pi$, $\lvert\operatorname{Im}p_\mu\rvert\le2\kappa_j$, with $\lVert\mathsf E_{\pm,l}(p)\rVert\le C_j\sqrt L\,\langle l\rangle^{-1}\prod_\mu(1+\lvert l_\mu\rvert)^{-m}$. Moreover $\mathsf E_-=P_{s+1}\mathsf E_-P_s$ and $\mathsf E_+=(1-P_{s+1})\mathsf E_+(1-P_s)$.
* (b) For every product $\nabla^i$ of $0\le i\le j-2$ fine differences, $\lVert\nabla^i\mathsf E_\pm(x,y)\rVert\le C_jL^{-\frac32-i}e^{-2\kappa_j\lvert x/L-y\rvert}$. Hence

```math
\sup_x\sum_ye^{\kappa_j\lvert x/L-y\rvert}\lVert\nabla^i\mathsf E_\pm(x,y)\rVert\le C_jL^{-\frac32-i},\qquad
\sup_y\sum_xe^{\kappa_j\lvert x/L-y\rvert}\lVert\nabla^i\mathsf E_\pm(x,y)\rVert\le C_jL^{\frac52-i}, \tag{8}
```

  also on tori with periodic or antiperiodic conditions and the periodic distance.
* (c) For $l\ne0$ and $p$ near $0$, $\lVert\mathsf E_{\pm,l}(p)\rVert\le C_j\sqrt L\,\lvert p\rvert^{j-1}\langle l\rangle^{-1}\prod_\mu(1+\lvert l_\mu\rvert)^{-m}$. For $l=0$, $\mathsf E_{-,0}(0)=\sqrt L\,P_-$ and $\mathsf E_{+,0}(0)=\sqrt L\,P_+$. In position space the factor is $L^{-2}\sqrt L=L^{-3/2}$.
* (d) Let $\xi$ be a spinor polynomial of degree $d\le j-2$ on $\mathbb Z^4$. Then $\mathsf E_\pm\xi$ is a polynomial of degree at most $d$ in $x$. Its coefficients of degree $d'$ are at most $C_jL^{-\frac32-d'}$ times the largest coefficient of $\xi$. Its part of degree $d$ is $L^{-\frac32-d}P_\mp\xi_{\rm top}(x)$.

## 3. The one-particle symbol

**Lemma 1.** There are absolute constants $y_0,c_1\in(0,1]$ and $C$ such that:

* (a) $\omega$, $k$ are analytic, $2\pi$-periodic and even for $\lvert\operatorname{Im}q_\mu\rvert\le y_0$. They and their first and second derivatives are bounded by $C$ there.
* (b) $E(q)=\frac12q\cdot q+O(\lvert q\rvert^4)$ and $\lvert E(q)\rvert\le C\lvert q\rvert^2$ for $\lvert\operatorname{Re}q_\mu\rvert\le\pi+\frac12$, $\lvert\operatorname{Im}q_\mu\rvert\le y_0$.
* (c) For real $q$ with $\lvert q_\mu\rvert\le\pi+\frac12$: $E(q)\ge\frac18\lvert q\rvert^2$. For complex $q$ with $\lvert\operatorname{Re}q_\mu\rvert\le\pi+\frac12$, $\lvert\operatorname{Im}q_\mu\rvert\le y_0$ and $\lvert\operatorname{Im}q\rvert\le c_1\lvert\operatorname{Re}q\rvert$: $\lvert E(q)\rvert\ge\frac1{16}\lvert\operatorname{Re}q\rvert^2$.

*Proof.* Let $b_\mu=2-2\cos q_\mu$. From $k=-1+\frac12\sum b_\mu$ and $\sin^2q_\mu=b_\mu-\frac14b_\mu^2$,

```math
\omega^2=1+\tfrac12\sum_{\mu<\nu}b_\mu b_\nu . \tag{9}
```

For real $q$, $b_\mu\in[0,4]$, so $\omega\ge1$. (a) Let $q=x+iy$ with $\lvert y_\mu\rvert\le\frac1{100}$. Then $\lvert\cos q_\mu-\cos x_\mu\rvert\le e^{1/100}-1$, so $b_\mu$ changes by at most $0.0202$. A product $b_\mu b_\nu$ changes by at most $8\cdot0.0202+0.0202^2\leq0.163$, and $\omega^2$ by at most $3\cdot0.163<\frac12$. So $\operatorname{Re}\omega^2\ge\frac12$, and the principal root is analytic and bounded. Cauchy's formula gives the derivatives for $y_0=\frac1{200}$.

(b) $E$ is even and analytic. By (9) $\omega=1+O(\lvert q\rvert^4)$, and $k=-1+\frac12q\cdot q+O(\lvert q\rvert^4)$. Away from $0$ boundedness suffices.

(c) For real $q$, $E\ge1+k=\frac12\sum b_\mu=2\sum\sin^2(q_\mu/2)$. For $\lvert t\rvert\le\frac\pi2+\frac14$ one has $\lvert\sin t\rvert\ge\frac12\lvert t\rvert$. This gives $\frac18\lvert q\rvert^2$. In general $\nabla E(0)=0$ and the second derivatives are bounded, so $\lvert E(x+iy)-E(x)\rvert\le C\lvert y\rvert(\lvert x\rvert+\lvert y\rvert)\le2Cc_1\lvert x\rvert^2$. Choose $c_1$ with $2Cc_1\le\frac1{16}$. $\square$

## 4. The filter

Put $y_1=\min(y_0,c_1)$ and

```math
\mathcal D=\lbrace p\in\mathbb C^4:\lvert\operatorname{Re}p_\mu\rvert<\pi+\tfrac12,\ \lvert\operatorname{Im}p_\mu\rvert<y_1\rbrace .
```

**Lemma 2.** Let $K\ge3$ be odd, $p\in\mathcal D$, $q_r=(p+2\pi r)/K$ with centred $r$.

* (a) $\lvert\operatorname{Re}q_{r,\mu}\rvert\le\pi+\frac1{2K}$. For $r\ne0$, $\lvert\operatorname{Re}q_r\rvert\ge2.6\,\lvert r\rvert/K$ and $\lvert\operatorname{Im}q_r\rvert\le c_1\lvert\operatorname{Re}q_r\rvert$.
* (b) $\lvert\eta_K(q_{r,\mu})\rvert\le2/\max(1,\lvert r_\mu\rvert)$. If $r_\mu\ne0$, also $\lvert\eta_K(q_{r,\mu})\rvert\le2\lvert p_\mu\rvert/\lvert r_\mu\rvert$.
* (c) $\lvert\eta_K(p_\mu/K)\rvert\ge\frac12$.
* (d) If $K=M_{s,N}$ and the history above $s$ has class $j$, then $\lvert\mathsf H_s(q_r)\rvert\le16\,e^{j/20}\prod_\mu\max(1,\lvert r_\mu\rvert)^{-1}$.

*Proof.* (a) $\pi+\frac12+\pi(K-1)=\pi K+\frac12$. If $r_\mu\ne0$, then $\lvert\operatorname{Re}p_\mu+2\pi r_\mu\rvert\ge2\pi\lvert r_\mu\rvert-\pi-\frac12\ge2.6\lvert r_\mu\rvert$. And $\lvert\operatorname{Im}q_r\rvert\le2y_1/K\le2.6c_1/K$.

(b) For $r_\mu=0$, $\eta_K$ is a mean of exponentials of modulus at most $e^{y_1/2}\le2$. Let $r_\mu\ne0$. The numerator is $\pm\sin(p_\mu/2)$, of modulus at most $1.01$ and at most $\sinh(\lvert p_\mu\rvert/2)\le\lvert p_\mu\rvert$ (here $\lvert p_\mu\rvert\le4$). The denominator is at least $K\lvert\sin(\operatorname{Re}q_{r,\mu}/2)\rvert\ge\frac K4\lvert\operatorname{Re}q_{r,\mu}\rvert\ge0.65\lvert r_\mu\rvert$, by $\lvert\sin t\rvert\ge\frac12\lvert t\rvert$ for $\lvert t\rvert\le\frac\pi2+\frac14$.

(c) For real $p_\mu$ and $t=p_\mu/2$, $\sin t/(K\sin(t/K))\ge\sin t/t\ge0.52$. The derivative of $\eta_K(p_\mu/K)$ in $p_\mu$ is a mean of exponentials times numbers $\lvert k/K\rvert\le\frac12$. So the imaginary part changes the value by at most $y_1$, and $y_1\le\frac1{200}$.

(d) By $\eta_{KK'}(x)=\eta_K(K'x)\eta_{K'}(x)$ we have $\prod_{t=s+1}^Nh_{L_t}(M_{t,N}q)=h_M(q)$. All $m_t\ge1$, so

```math
\mathsf H_s(q)=h_M(q)\prod_{t=s+1}^Nh_{L_t}(M_{t,N}q)^{m_t-1}. \tag{10}
```

Each factor $h_{L_t}(M_{t,N}q_r)$ is a mean of plane waves with frequencies at most $\frac12L_tM_{t,N}=\frac12M_{t-1,N}$ in each direction. The imaginary part of $q_r$ is $\operatorname{Im}p/M$, and $M_{t-1,N}/M=1/M_{s,t-1}\le3^{-(t-1-s)}$. With (1) the product in (10) is at most

```math
\exp\Bigl\{\tfrac12\sum_\mu\lvert\operatorname{Im}p_\mu\rvert\sum_{i\ge0}3^{-i}(j-2+i)\Bigr\}\le\exp\Bigl\{2y_1\Bigl(\tfrac32(j-2)+\tfrac34\Bigr)\Bigr\}\le e^{j/20}.
```

Estimate $h_M(q_r)$ by (b). $\square$

**Remark.** Here the number of steps drops out. The growth of the index is paid by the factor $3^{-i}$. Condition (1) is used only through $\sum_{i\ge0}3^{-i}(J_{s+1+i}-2)\le C_j$. One factor $h_{L_t}$ is kept from every step, and their product is $h_M$. This is where $J_t\ge2$ is needed.

## 5. The projection

Let the history above $s$ have class $j$, $M=M_{s,N}$. Separate the term $r=0$ of (4):

```math
v_s=\mathsf u+\frac{\mathsf a\,\mathsf d}\Delta,\qquad\mathsf a=\mathsf H_s(p/M)^2,\quad \mathsf d=M\sin(p/M),\quad\Delta=M^2E(p/M),\quad\mathsf e=(\omega-k)(p/M). \tag{11}
```

$\mathsf u$ is the sum over $r\ne0$. For $s=N$ read $M=1$, $\mathsf a=1$, $\mathsf u=0$.

**Lemma 3.** On $\mathcal D$ the functions $\mathsf u,\mathsf a,\mathsf d,\Delta,\mathsf e$ are analytic and bounded by $C_j$. $\mathsf u$ and $\mathsf d$ are odd, the others even. If $p\in\mathcal D$, $p\ne0$ and $\lvert\operatorname{Im}p\rvert\le c_1\lvert\operatorname{Re}p\rvert$, then $\lvert\Delta(p)\rvert\ge\frac1{16}\lvert\operatorname{Re}p\rvert^2$ and $\lvert v_s(p)\rvert\le C_j/\lvert\operatorname{Re}p\rvert$. For real $p\in\mathcal D$, $\Delta\ge\frac18\lvert p\rvert^2$.

*Proof.* For $r\ne0$ Lemma 2(a) and Lemma 1(c) give $\lvert E(q_r)\rvert\ge\frac1{16}\lvert\operatorname{Re}q_r\rvert^2$, while $\lvert\sin q_r\rvert\le C\lvert\operatorname{Re}q_r\rvert$. So $\frac1M\lvert\mathsf w(q_r)\rvert\le C(M\lvert\operatorname{Re}q_r\rvert)^{-1}\le C/\lvert r\rvert$. With Lemma 2(d)

```math
\lvert\mathsf u(p)\rvert\le C_j\sum_{0\ne r\in\mathbb Z^4}\frac1{\lvert r\rvert}\prod_\mu\max(1,\lvert r_\mu\rvert)^{-2}\le C_j .
```

$\lvert\mathsf a\rvert\le C_j$ by Lemma 2(d), and $\lvert\mathsf d\rvert\le C\lvert p\rvert$, $\lvert\Delta\rvert\le C\lvert p\rvert^2$ by Lemma 1(b). The symmetries hold because the centred $r$ form a symmetric set. The lower bounds for $\Delta$ are Lemma 1(c) at $q=p/M$. The cone condition does not change under scaling. The bound on $v_s$ follows from (11), since $\lvert\operatorname{Re}p\rvert$ is bounded on $\mathcal D$. $\square$

**The common denominator.** Since $\sin q\cdot\sin q=\omega^2-k^2$, we have $\mathsf d\cdot\mathsf d=\Delta\,\mathsf e$. Put

```math
\mathsf R=\Delta(1+\mathsf u\cdot\mathsf u)+2\mathsf a\,\mathsf d\cdot\mathsf u+\mathsf a^2\mathsf e . \tag{12}
```

Where $\Delta\ne0$, $\mathsf R=\Delta(1+v_s\cdot v_s)$. Hence (5) reads

```math
P_s=P_-+\gamma_5\frac\Delta{\mathsf R}+i\gamma_5\,\gamma\cdot\frac{\Delta\,\mathsf u+\mathsf a\,\mathsf d}{\mathsf R}. \tag{13}
```

**Lemma 4.** There is $\kappa_j>0$ such that $\lvert\mathsf R\rvert\ge c_j$ for $\lvert\operatorname{Re}p_\mu\rvert\le\pi+\frac14$, $\lvert\operatorname{Im}p_\mu\rvert\le2\kappa_j$.

*Proof.* By Lemma 3 and Cauchy's formula $\lvert\nabla\mathsf R\rvert\le C_j$ on $\mathcal D'=\lbrace\lvert\operatorname{Re}p_\mu\rvert\le\pi+\frac14,\lvert\operatorname{Im}p_\mu\rvert\le\frac{y_1}2\rbrace$. At $p=0$: $\Delta=0$, $\mathsf d=0$, $\mathsf a=1$, $\mathsf e=2$, so $\mathsf R(0)=2$. Hence $\mathsf R\ge1$ for real $\lvert p\rvert\le\rho_j$. For other real $p\in\mathcal D'$, $v_s(p)$ is real and finite, so $\mathsf R=\Delta(1+\lvert v_s\rvert^2)\ge\Delta\ge\frac18\rho_j^2$. So $\mathsf R\ge2c_j$ at all real points of $\mathcal D'$. By the gradient bound $\lvert\mathsf R\rvert\ge c_j$ if the imaginary part is small. $\square$

Note that no lower bound of $\mathsf a$ away from $0$ was used.

*Proof of Theorem 1.* (a) By Lemmas 3 and 4 the right side of (13) is analytic and bounded by $C_j$ for $\lvert\operatorname{Re}p_\mu\rvert\le\pi+\frac14$, $\lvert\operatorname{Im}p_\mu\rvert\le2\kappa_j$. For real $p\notin2\pi\mathbb Z^4$ it is $P[v_s(p)]$. By (4) $v_s$ is $2\pi$-periodic there. So the translates of the function by $2\pi\mathbb Z^4$ agree on the overlaps, and they define one analytic periodic function on the strip. At real $p$ it is a limit of orthogonal projections of rank two.

(b) By (13) $P_s=P_-+\gamma_5f+i\gamma_5\gamma\cdot w$ with $f$ even, $w$ odd, both real for real $p$. For real $p$, $\overline{P_s(-p)}=P_-+\gamma_5f(p)+i\gamma_5\,\overline\gamma\cdot w(p)$. Use $\mathcal J\overline{\gamma^\mu}=\gamma^\mu\mathcal J$ and continue analytically. The relation for the kernel $\int\frac{dp}{(2\pi)^4}e^{ip\cdot z}P_s(p)$ follows by the substitution $p\to-p$ in the complex conjugate.

(c) By Lemma 1(b), $\Delta=\frac12p\cdot p+O(\lvert p\rvert^4)$ with a constant independent of $M$, because $M^2(\lvert p\rvert/M)^4\le\lvert p\rvert^4$. Similarly $\mathsf d=p+O(\lvert p\rvert^3)$. $\mathsf a$ is even, analytic and bounded, so $\mathsf a=1+O(C_j\lvert p\rvert^2)$, and $\mathsf u$ is odd, so $\mathsf u=O(C_j\lvert p\rvert)$. Insert this in (13) with $\mathsf R(0)=2$: the term $\gamma_5\Delta/\mathsf R$ is $O(\lvert p\rvert^2)$ and the last term is $\frac i2\gamma_5\gamma\cdot p+O(\lvert p\rvert^2)$. For real $p\ne0$, $\mathsf a\,\mathsf d/\Delta=\frac{2p}{\lvert p\rvert^2}(1+O(C_j\lvert p\rvert^2))+O(\lvert p\rvert)$ and $\mathsf u=O(C_j\lvert p\rvert)$.

(d) Let $\nu$ be the direction of the largest component of $z=x-y$. Shift the contour to $\operatorname{Im}p_\nu=2\kappa_j\operatorname{sign}z_\nu$. The sides cancel by periodicity. This gives $C_je^{-2\kappa_j\lvert z\rvert}$. On a torus of side $n$ the momentum sum, over $\frac{2\pi}n\mathbb Z^4$ or over the shifted points, is the sum over the images $z+nk$ with signs, by Poisson's formula. It is at most $C_je^{-\kappa_j\lvert z\rvert_{\rm per}}$.

(e) The graph was discussed at (5), and $\mathsf X_s^\dagger\mathsf X_s=\lvert v_s\rvert^2$ since $\gamma\cdot v_s$ is Hermitian for real $v_s$. The bound is Lemma 3. $\square$

## 6. One step

*Proof of Theorem 2.* (a) follows from Lemma 2(b), (c) with $K=L$. The change from $\max(1,\lvert l_\mu\rvert)$ to $1+\lvert l_\mu\rvert$ costs $2^{m}$ per axis.

(b) The history above $s+1$ has class $j+1$. Let $l\ne0$. By Lemma 2(a) with $K=L$ the point $q_l$ lies in $\mathcal D$, $\lvert\operatorname{Re}q_l\rvert\ge2.6\lvert l\rvert/L$, and $\lvert\operatorname{Im}q_l\rvert\le c_1\lvert\operatorname{Re}q_l\rvert$. Lemma 3 at level $s+1$ shows that $v_{s+1}$ is analytic at $q_l$ and bounded by $C_{j+1}L/\lvert l\rvert$. The constant depends on $j$ only.

(c) The identity is (3) for real $p$, and both sides are meromorphic in $\mathcal D'$. By (a), (b) the sum over $l\ne0$ is at most $C_j\sum_{l\ne0}L^{-1}\prod_\mu(1+\lvert l_\mu\rvert)^{-2m}L/\lvert l\rvert\le C_j$. $\square$

(F1) is (a). (F2) is Theorem 1(a), (b), (c) and the last remark of §1. (F3) is Theorem 1(e) with Theorem 2(b), (c).

## 7. The open ends

*Proof of Theorem 3(a).* For $l\ne0$ the functions in (6) are analytic by Theorems 1, 2, and

```math
\lVert\mathsf E_{\pm,l}\rVert\le C_j\lvert t_l\rvert\Bigl(1+\frac L{\lvert l\rvert}\Bigr)\le C_j\sqrt L\,\langle l\rangle^{-1}\prod_\mu(1+\lvert l_\mu\rvert)^{-m},
```

because $L/\lvert l\rvert\ge2$.

For $l=0$ the factor $v_{s+1}(q_0)$ has a pole. Let $p$ be real, $p\notin2\pi\mathbb Z^4$. The range of $P_s$ is the graph of $\mathsf X_s$, so $P_-P_s=\mathsf X_sP_+P_s$. Insert Theorem 2(c) and solve for the term $l=0$:

```math
t_0\,\mathsf X_{s+1}(q_0)P_+P_s=\frac1{t_0}\Bigl[P_-P_s-\sum_{l\ne0}t_l^2\,\mathsf X_{s+1}(q_l)P_+P_s\Bigr]. \tag{14}
```

The kernel of $P_s$ is $\lbrace(-\mathsf X_s^\dagger z_-,z_-)\rbrace$, so in the same way, with $\mathsf X^\star=i\gamma\cdot v$ (this is $\mathsf X^\dagger$ for real momenta),

```math
-t_0\,\mathsf X_{s+1}^\star(q_0)P_-(1-P_s)=\frac1{t_0}\Bigl[P_+(1-P_s)+\sum_{l\ne0}t_l^2\,\mathsf X^\star_{s+1}(q_l)P_-(1-P_s)\Bigr]. \tag{15}
```

By Theorems 1 and 2 the right sides are analytic near the set in (a) and bounded by $C_j\lvert t_0\rvert^{-1}\le C_j\sqrt L$. The left sides are meromorphic, so (14), (15) are their continuations, and the singularity at $p=0$ is removable. The remaining parts $t_0P_+P_s$, $t_0P_-(1-P_s)$ of (6) are at most $C_jL^{-1/2}$. This proves the bound.

For real $p\notin2\pi\mathbb Z^4$ the vector $(z_+,\mathsf X_{s+1}(q_l)z_+)$ lies in $\operatorname{ran}P_{s+1}(q_l)$, and $(-\mathsf X_{s+1}^\dagger z_-,z_-)$ in $\ker P_{s+1}(q_l)$. This gives the two identities for $\mathsf E_\pm$, first at these $p$ and then everywhere by continuity.

*Proof of (b).* The normalization in (7) is that of (2): with $\mathsf E_l=t_l$ (7) gives $L^{3/2}\mathsf w_m(x-Ly)$, the kernel of $S^\dagger$. In (6) and (13) every function of $q_l$ is $2\pi$-periodic in $q_l$, and $p\mapsto p+2\pi e_\nu$ permutes the $q_l$ modulo $2\pi$. So the integrand of (7) is periodic in $p$. A difference $\nabla_\nu$ multiplies the term $l$ by $e^{iq_{l,\nu}}-1$, of modulus at most $C\langle l\rangle/L$. We need

```math
\Sigma_i=\sum_{l\in\mathbb Z^4}\langle l\rangle^{i-1}\prod_\mu(1+\lvert l_\mu\rvert)^{-m}<\infty\qquad(0\le i\le j-2=m-1). \tag{16}
```

For $i=0$ use $\langle l\rangle^{-1}\le\prod_\mu(1+\lvert l_\mu\rvert)^{-1/4}$ and $m\ge1$. For $i\ge1$ we have $m\ge2$ and $\langle l\rangle^{i-1}\le\sum_\mu(1+\lvert l_\mu\rvert)^{i-1}$. In each term one variable has the exponent $i-1-m\le-2$, the others $-m\le-2$.

Now write $e^{-ip\cdot y}e^{iq_l\cdot x}=e^{ip\cdot(x/L-y)}e^{2\pi il\cdot x/L}$. Let $\nu$ be the direction of the largest component of $\zeta=x/L-y$. Shift the contour to $\operatorname{Im}p_\nu=2\kappa_j\operatorname{sign}\zeta_\nu$. The integrand is at most $e^{-2\kappa_j\lvert\zeta\rvert}C_j\sqrt L\,L^{-i}\Sigma_i$. With $L^{-2}$ this is $C_jL^{-\frac32-i}e^{-2\kappa_j\lvert\zeta\rvert}$. Summation over $y$ gives the first bound of (8). For fixed $y$ there are at most $CL^4(1+a)^3$ sites $x$ with $a\le\lvert x/L-y\rvert<a+1$, which gives the second. On a torus the kernel is the sum over images with signs. The periodic distance is at most the distance to each image, so the sums over the torus are bounded by those over the infinite lattice.

*Proof of (c).* If $l_\nu\ne0$, the second bound of Lemma 2(b) gives $\lvert\eta_L(q_{l,\nu})\rvert^m\le C_j\lvert p\rvert^m\lvert l_\nu\rvert^{-m}$. So $\lvert t_l\rvert$ has the additional factor $C_j\lvert p\rvert^m$, and all other factors in (6) are bounded as before. For $l=0$ evaluate at $p=0$: $t_0=L^{-1/2}$, $t_l=0$ for $l\ne0$, $P_s(0)=P_-$. By (14) $\mathsf E_{-,0}(0)=t_0P_+P_-+\sqrt L\,P_-P_-=\sqrt L\,P_-$. By (15) $\mathsf E_{+,0}(0)=\sqrt L\,P_+$.

*Proof of (d).* By (b) with $i=0$ the sum $\sum_y\mathsf E(x,y)\xi(y)$ converges absolutely. Applied to a plane wave $e^{ip\cdot y}\zeta$, $\mathsf E$ gives $L^{-2}\sum_le^{iq_l\cdot x}\mathsf E_l(p)\zeta$. Differentiate at $p=0$ up to $d$ times. By (c) the terms $l\ne0$ vanish to the order $m=j-1>d$. So

```math
(\mathsf E\xi)(x)=L^{-2}\bigl[\mathsf E_0(-i\partial_z)\,\xi(z)\bigr]_{z=x/L}. \tag{17}
```

The Taylor coefficients of $\mathsf E_0$ at $0$ are at most $C_j\sqrt L$, by (a) and Cauchy's formula. A monomial of degree $d'$ in $x/L$ gives $L^{-d'}$. The top part comes from $\mathsf E_0(0)$. $\square$

## 8. The rank in a slowly varying field

This section is not needed for (F1)–(F3). It supplies the homotopy in the proof of `prop:curved`(i). There the path $P[(1-\tau)v_s+\tau v_N]$ is called smooth at $p=0$. We use another path, for which smoothness is evident.

$\mathcal V_U$ is the lift of `filled-states.md`, §5.2, on one lattice, and $\eta=\sup_p\lVert1-U_p\rVert$.

**Proposition 4.** Let the history above $s$ have class $j$. (a) There is a family $\mathsf K_\tau(p)$, $0\le\tau\le1$, of Hermitian matrices for real $p$, continuous in $\tau$, smooth and $2\pi$-periodic in $p$, with $\mathsf K_\tau^2=1$, $\mathsf K_0=2P_s-1$, $\mathsf K_1=2P_N-1$ and $\lvert\partial^\alpha\mathsf K_\tau\rvert\le C_{j,\alpha}$. (b) There is $\eta_j>0$ such that for $\eta\le\eta_j$ the matrices $\mathcal V_U(2P_s-1)$ and $H(U)$ on the same torus are invertible and have the same number of positive eigenvalues.

*Proof.* (a) Write $2P[v]-1=\gamma_5(n_0+i\gamma\cdot\vec n)$ with the unit vector $n=n[v]=(1-\lvert v\rvert^2,2v)/(1+\lvert v\rvert^2)\in S^4$. Every unit vector gives a Hermitian matrix with square one. By Theorem 1(c), for $s$ and for $N$, there is $\rho\le1$, depending on $j$, such that $v=v_s$ and $v=v_N$ satisfy $\lvert v-2p/\lvert p\rvert^2\rvert\le\frac1{2\lvert p\rvert}$ for $0<\lvert p\rvert\le\rho$. Let $\chi$ be a smooth function on the momentum torus, $0\le\chi\le1$, $\chi=1$ for $\lvert p\rvert\le\rho/2$ and $\chi=0$ outside $\lvert p\rvert<\rho$.

*First and last part of the path:* $n[(1-\tau(1-\chi))v]$ for $v=v_s$, and backwards for $v=v_N$. For $\lvert p\rvert\le\rho/2$ it is constant in $\tau$ and smooth by Theorem 1. For $\lvert p\rvert\geq\rho/2$, $v=\mathsf u+\mathsf a\mathsf d/\Delta$ is smooth with bounded derivatives by Lemma 3.

*Middle part:* the normalized segment from $n=n[\chi v_s]$ to $n'=n[\chi v_N]$. Outside $\lvert p\rvert<\rho$ both are $n[0]$, and at $p=0$ they agree. Elsewhere let $x=\chi v_s$, $y=\chi v_N$ and $b=2\chi p/\lvert p\rvert^2$. Then $\lvert x-b\rvert,\lvert y-b\rvert\le\frac14\lvert b\rvert$. So $x\cdot y\ge0$ and $\frac35\le\lvert x\rvert/\lvert y\rvert\le\frac53$ if $b\ne0$. The formula for stereographic coordinates gives

```math
1+n\cdot n'=2-\frac{2\lvert x-y\rvert^2}{(1+\lvert x\rvert^2)(1+\lvert y\rvert^2)}\ge\frac{2(1+\lvert x\rvert^2\lvert y\rvert^2)}{(1+\lvert x\rvert^2)(1+\lvert y\rvert^2)}\ge\frac{2}{2.2} ,
```

because $\lvert x\rvert^2+\lvert y\rvert^2\le(\frac53+\frac35)\lvert x\rvert\lvert y\rvert\le1.2(1+\lvert x\rvert^2\lvert y\rvert^2)$. Hence $\lvert(1-\tau)n+\tau n'\rvert^2=1-2\tau(1-\tau)(1-n\cdot n')\ge\frac12(1+n\cdot n')\ge0.4$. So the normalization is smooth with bounded derivatives.

(b) By (a) the position kernels satisfy $\lVert\widehat{\mathsf K}_\tau(z)\rVert\le C_j(1+\lvert z\rvert)^{-9}$. In $\mathcal V_U(\mathsf K_\tau)^2-\mathcal V_U(\mathsf K_\tau^2)$ a transport along two successive paths of lengths at most $4\lvert z_1\rvert$, $4\lvert z_2\rvert$ is compared with the transport along one path. This costs at most $C(\lvert z_1\rvert+\lvert z_2\rvert)^2\eta$, by sorting the steps on the covering lattice. The sum of $\lvert z\rvert^2(1+\lvert z\rvert)^{-9}$ over $\mathbb Z^4$ is finite. So $\lVert\mathcal V_U(\mathsf K_\tau)^2-1\rVert\le C_j\eta$, by row and column sums. The lift is Hermitian, because the set of the 24 orders of the axes is invariant under reversal. For $\eta\le\eta_j$ no eigenvalue crosses zero for $0\le\tau\le1$, and the number of positive eigenvalues is constant. At $\tau=1$ we have the lift of $H/\omega$. Let $H_\tau=H\,((1-\tau)/\omega+\tau)$. Both $H_\tau$ and $H_\tau^{-1}=H\omega^{-2}((1-\tau)/\omega+\tau)^{-1}$ are analytic in a fixed strip. So $\mathcal V_U(H_\tau)\mathcal V_U(H_\tau^{-1})=1+O(\eta)$ in norm, and $\mathcal V_U(H_\tau)$ is invertible. At $\tau=1$ it is $\mathcal V_U(H)=H(U)$, since $H$ couples nearest neighbours only. $\square$

With the index theorem of the article (`thm:index`) for $H(U)$ this gives $\operatorname{rank}P_s(U)\equiv\operatorname{rank}P_+$ modulo $4$.

## 9. Use, and open points

**What this file replaces.** The quotations of `overlap_schedule_bands_dec26.md`, §§2–3, for (F1)–(F3), for the free part of (I3), and for the slope of $P_s$ at $0$. Lemmas 5.1 and 5.2 of `filled-states.md` follow from (F1)–(F3) as shown there. Lemma 5.2 is contained in Theorem 3.

**Dependence of constants.** The constants for $P_s$ depend on the class $j$ of the history above $s$. In a step $s+1\to s$ the data of level $s+1$ have class $J_{s+1}+1$. So all constants of the step depend on $J_{s+1}$ only.

**Not proved here.**

1. *Curved fields.* The remaining statements of (I3), on the ends in a field with small plaquettes and on their link derivatives, are Theorem 5.7 of `filled-states.md`. An exponential weight with a rate independent of $L$ is proved for the flat ends only.
2. *The pair number $\mathsf Q$ of (I3).* Its bound $\varkappa_L$ may depend on $L$. It comes from the inverse in Lemma 5.1 and Theorem 5.7 of `filled-states.md`. We did not study it here.
3. *The algebra* that identifies (6) with the replacement of an unpaired slot is in `filled-states.md`, §4 and Lemmas 5.1, 5.2.
4. *Order $i=j-1$.* The sum (16) diverges logarithmically in $L$ for $i=j-1$. We claim nothing for this order.
5. *Size of $\kappa_j$.* We give no explicit value. The proof gives a very small number.

There is no open point in the statements (F1)–(F3) or in (8).

## 10. Numerical test (not a proof)

A scratch program (C++, double precision, not in the repository; two runs of 24 and 21 seconds) evaluated (4), (13), (6). Alias sums over $r$ were cut at $\lvert r_\mu\rvert\le2$. For the ends the cut was $1$ at level $s+1$, and $\lvert l_\mu\rvert\le4$. Compared with the complete sums for $M=27$ at 40 real momenta, the cut at $2$ changed $v_s$ by at most $3\cdot10^{-5}$ ($m_t=2,2,2$ and $2,3,4$), the cut at $1$ by $5\cdot10^{-6}$ ($m_t=3,4,5$). Suprema are maxima over sampled momenta (3000 points with random signs of the imaginary parts for the projection, 32 for the ends). They are lower bounds of the true suprema.

* Identity (3) against (4) with complete sums ($L=5$ over $L=3$, $m=2,3$): error $2\cdot10^{-16}$.
* *Projection.* "Growing" means $L_t=3$ and an index that grows by one in every step, starting from $j$. The entries are $\min\lvert\mathsf R\rvert$ / $\max\lVert P_s\rVert$ on $\lvert\operatorname{Im}p_\mu\rvert=\kappa$ for all $\mu$.

| $j$, steps | $\kappa=0$ | $\kappa=0.1$ | $\kappa=0.3$ | $\kappa=0.5$ |
|---|---|---|---|---|
| any, 0 | 2.000 / 1.00 | 1.995 / 1.03 | 1.612 / 1.29 | 0.552 / 4.34 |
| 3, 1 | 1.939 / 1.00 | 1.934 / 1.03 | 1.806 / 1.29 | 1.377 / 2.14 |
| 3, 5 | 1.900 / 1.00 | 1.888 / 1.03 | 1.736 / 1.31 | 1.314 / 2.21 |
| 3, 20 | 1.900 / 1.00 | 1.888 / 1.03 | 1.736 / 1.31 | 1.314 / 2.21 |
| 6, 1 | 1.368 / 1.00 | 1.349 / 1.06 | 0.935 / 1.88 | 0.062 / 40.8 |
| 6, 5 | 1.297 / 1.00 | 1.258 / 1.07 | 0.832 / 2.00 | 0.026 / 89.7 |
| 6, 20 | 1.297 / 1.00 | 1.258 / 1.07 | 0.832 / 2.00 | 0.026 / 89.8 |

  Nothing changes between 5 and 20 steps to the digits shown (except the last entry). For $j=6$ the denominator is nearly zero at $\kappa=0.5$ in these diagonal directions, so the strip is not much wider than that. Constant indices and mixed ratios $L_t\in\{3,5,7,9,27\}$ behave in the same way.
* *Residue.* $\max\lvert v_s-2p/\lvert p\rvert^2\rvert$ for $\lvert p\rvert<0.3$ was at most $0.11$ for $j=3$ and $0.25$ for $j=6$, for 0 to 20 steps.
* *Kernel.* On an antiperiodic torus with 20 sites per side, along an axis, the decay rate between distances 2 and 7 was 1.26 for the Wilson projection. For growing indices it was 2.20, 2.03, 2.03 ($j=3$) and 1.41, 1.36, 1.36 ($j=6$) after 1, 5, 20 steps.
* *Ends.* $\max_p\sum_l\lVert\mathsf E_{-,l}\rVert\langle l\rangle^i/\sqrt L$ was between $1.00$ and $1.11$ for $j=3,6$, $L=3,9,27$, with 0, 3, 12 finer steps, $\kappa=0$ and $0.2$, and all $i\le j-2$. The maximum is attained near $p=0$ by the term $l=0$. Without this term, and with half of the points near the edge of the zone, the sums were at most $0.73$ ($j=3$, $i\le1$) and $1.44$ ($j=6$, $i\le4$). They did not grow with $L$ or with the number of steps. The end $\mathsf E_+$ was not computed.

## 11. Points that a referee should check first

1. (10) and the exponent in Lemma 2(d): one factor $h_M$ is split off, and the rest is bounded by a geometric series. This is the only place where the number of steps enters.
2. Lemma 1(c) and Lemma 2(a): the cone condition holds at all aliases $r\ne0$ on a strip in $p$ of absolute width, also for real parts up to $\pi+\frac12$.
3. Lemma 4: positivity of $\mathsf R$ at real points comes from $\mathsf R=\Delta(1+\lvert v_s\rvert^2)$. Near $0$ it comes from $\mathsf R(0)=2$. The width $\kappa_j$ then depends only on the bound of the gradient.
4. The passage from class $j$ at $s$ to class $j+1$ at $s+1$ in Theorem 2(b).
5. (14), (15): the pole of the term $l=0$ is removed by the reproduction identity and not by an estimate.
6. The normalization $L^{-2}$ in (7) and the powers in (8).
