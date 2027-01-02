# The predictor of the gauge block, and the response of the fine field

**Status.**

* Part (a), old input `in:ch3-predictor`: proved completely, with explicit constants. In addition: the list (ch3-axial) is never empty (Lemma A1, constant $C=1$), a holomorphic extension with radius of order $1/L$ (Lemma A4), and the derivative at $V=1$ (Lemma A5).
* Part (b), old input `ext:ch5-response`: proved completely for the Gaussian chart that is written out in §B1. The old text describes this chart partly in words. The hypotheses (S1)–(S6) state exactly what we take from it, and **a reader must check that the chart of the final text satisfies them**. Two points differ from the quoted wording:
  1. The statement needs that the coarse field is good and no fine link is fixed in a window of radius of order $b$ around $X$, not only on $X$. This holds for the terms to which it is applied (a single occurrence of $E$, alone in its cluster, no seed; ch05, eq:ch5-single).
  2. The bound on $\mathsf e$ is $C_L(1+b)^C(t+e^{-c_Lb})$. By ch05, Lemma "Comparison of scales", $e^{-c_Lb}\le t$ after the delay, and the quoted bound follows.
* The restriction $n_{b_{s+1}}(X)<L^{1/3}$ is used only to place $X$ in a window of radius $C(1+b)$. The bounds (ch5-split) hold for all distances.

Notation is that of ch03 and ch05. $r(g)=\lVert1-g\rVert$, $\mathsf s(g)=\frac12r(g)^2$ on $\mathrm{SU}(2)$.

---

# Part (a): the minimizers

## A0. Statement and use

$\mathsf D=\mathsf D_y$ is a cube of odd side $n\le(2j+6)L$ centred at the root $Ly$; $V(\pi)$ is the transport along $\pi$. For a normalized frame $H$ (that is $H_{Ly}=1$) and an order $\sigma$ of the axes put

```math
W^\sigma_{xx'}=H_xV(\sigma_{xx'})H_{x'}^{-1},\qquad \varepsilon(H,V)=\max_{x,x',\sigma}r(W^\sigma_{xx'}).
```

The smooth branch of the definition is used if $\varepsilon(H,V)<\epsilon_F$ for the axial frames $H=H^{\sigma'}$. For the theorem it is enough that this holds for *one* frame $H$ of this kind, so the reading of "compared in the axial frame" (one order, or every order) does not matter.

**Theorem A.** Let $0<\epsilon_F\le\frac1{10}$ and $0<\epsilon_Q\le1$.

1. If $\varepsilon(H,V)<\epsilon_F$ for one axial frame $H$, then $F_y(\cdot;V)$ has exactly one minimizer $h$ with $h_{Ly}=1$. On the open set of these $V$ it is a real analytic function of $V$.
2. If $\min_g\sum_x\mathsf w(x-Ly)\mathsf s(X_xg^{-1})<\epsilon_Q$, the minimizer $g=Q_b$ is unique and equals $M/\lvert M\rvert$, $M=\sum_x\mathsf w(x-Ly)X_x$. On the open set where both frames are fixed branches (smooth, or a fixed axial frame) and this inequality holds, $Q_b$ is real analytic in $V$.
3. Put $\epsilon_j=\dfrac{\min(\epsilon_F,\frac14\sqrt{\epsilon_Q})}{8(2j+6)+1}$. If $V_e=e^{a_e}$ with $\max_e\lvert a_e\rvert\le\epsilon_j/L$, then $V$ lies in the open sets of 1 and 2 for all $y$, $b$. The number $\epsilon_j$ does not depend on $L$.

*Use.* ch03 uses uniqueness for the covariance of the kernel. ch04, ch05 use analyticity and the linearization near $V=1$ (Lemmas A4, A5).

**Quaternions.** Identify $\mathbb H=\lbrace \lambda g:\lambda\ge0,g\in\mathrm{SU}(2)\rbrace$ with $\mathbb R^4$. The operator norm $\lvert\cdot\rvert$ is then the Euclidean norm, it is multiplicative, $\langle p,q\rangle=\frac12\operatorname{Tr}p q^\dagger$, and for unit quaternions $\mathsf s(pq^{-1})=1-\langle p,q\rangle=\frac12\lvert p-q\rvert^2$. For $m\ne0$ let $N(m)=m/\lvert m\rvert$. "Real" means a real multiple of $1$.

## A1. The list of axial frames is not empty

**Lemma A1.** For every $V$ and every order $\sigma$ there is $x_0\in\mathsf D$ such that the axial frame $H$ with starting point $x_0$ and order $\sigma$, normalized at $Ly$, satisfies $\sum_{e\subset\mathsf D}r(H_{e^-}V_eH_{e^+}^{-1})\le\lvert\mathsf D\rvert^{1/4}\sum_{p\subset\mathsf D}r(V_p)$.

*Proof.* The normalization multiplies $H$ from the left by a fixed group element and does not change $r$. So take $H_x=V(\sigma_{x_0,x})$. Let $\sigma=(\sigma_1,\dots,\sigma_4)$ and let $e$ have direction $\sigma_i$. The paths from $x_0$ to $e^-$ and to $e^+$ agree in the stages before $i$, up to a step along $\sigma_i$ at the end of stage $i$, and run parallel at distance one in the stages $k>i$. So $H_{e^-}V_eH_{e^+}^{-1}$ is a product of conjugates of $V_p^{\pm1}$, where $p$ runs over the plaquettes between the parallel lines, each once. Since $r(gg')\le r(g)+r(g')$ and $r$ is a class function, $r(H_{e^-}V_eH_{e^+}^{-1})\le\sum r(V_p)$ over these $p$.

Fix a plaquette $p$ in the plane $(\sigma_i,\sigma_k)$, $i<k$. If it occurs for $(e,x_0)$, then $e$ has direction $\sigma_i$. The coordinates of $e^-$ in the directions $\sigma_l$, $l<k$, are those of $p$, and the coordinates of $x_0$ in the directions $\sigma_l$, $l>k$, are those of $p$. The remaining $1+(4-k)$ coordinates of $e^-$ and $k$ coordinates of $x_0$ take at most $n$ values each. So $p$ occurs for at most $n^5$ pairs $(e,x_0)$. The average over the $n^4$ points $x_0$ of the left side is at most $n\sum_pr(V_p)$. $\square$

## A2. Uniqueness of the frame

Fix $V$ and an axial frame $H$ with $\varepsilon:=\varepsilon(H,V)<\epsilon_F\leq\frac1{10}$. Write $h=kH$. Then

```math
F_y(h;V)=\lvert\mathsf D\rvert^{-2}\sum_{x,x'}\operatorname*{av}_\sigma\tfrac12\lvert k_xW^\sigma_{xx'}-k_{x'}\rvert^2=:F(k). \tag{A.1}
```

$F$ does not change if all $k_x$ are multiplied from the left by the same unit quaternion. We therefore minimize over all $k\in\mathrm{SU}(2)^{\mathsf D}$ and normalize later. A minimizer exists by compactness. Put $\overline W_{xx'}=\operatorname{av}_\sigma W^\sigma_{xx'}$. The reversal of the path $\sigma_{xx'}$ is the path from $x'$ to $x$ in the reversed order. So $\overline W_{xx'}^\dagger=\overline W_{x'x}$. Moreover $\overline W_{xx}=1$ and $\lvert\overline W_{xx'}-1\rvert\le\varepsilon$. Let

```math
\bar k=\lvert\mathsf D\rvert^{-1}\sum_xk_x,\qquad(Ek)_x=\lvert\mathsf D\rvert^{-1}\sum_{x'}k_{x'}(\overline W_{x'x}-1),\qquad\lvert(Ek)_x\rvert\le\varepsilon\sup\lvert k\rvert .
```

**Step 1: a minimizer has a large mean.** In the space $L^2$ of the uniform measure on $(x,x',\sigma)$, $F(k)\le F(1)\le\frac12\varepsilon^2$ gives $\lVert k_xW^\sigma_{xx'}-k_{x'}\rVert\le\varepsilon$. So $\lVert k_x-k_{x'}\rVert\le2\varepsilon$ and

```math
1-\lvert\bar k\rvert^2=\lvert\mathsf D\rvert^{-1}\sum_x\lvert k_x-\bar k\rvert^2=\tfrac12\lVert k_x-k_{x'}\rVert^2\le2\varepsilon^2 .
```

Hence $\lvert\bar k\rvert\ge\sqrt{1-2\varepsilon^2}\ge0.989$. We normalize by left multiplication so that $\bar k$ is real and positive.

**Step 2: the equation.** As a function of one $k_x$ with the others fixed, $F(k)=\mathrm{const}-2\lvert\mathsf D\rvert^{-1}\langle k_x,m'_x\rangle$ with $m'_x=\lvert\mathsf D\rvert^{-1}\sum_{x'\ne x}k_{x'}\overline W_{x'x}$. At a minimizer $m'_x=\lvert m'_x\rvert k_x$. So $m_x:=\bar k+(Ek)_x=m'_x+\lvert\mathsf D\rvert^{-1}k_x$ is a positive multiple of $k_x$:

```math
k_x=N\bigl(\bar k+(Ek)_x\bigr). \tag{A.2}
```

**Step 3: two solutions agree.** Let $k,k'$ be solutions of (A.2) in $\mathrm{SU}(2)^{\mathsf D}$ with real means $\ge\sqrt{0.98}$. Put $u=k-k'$, $k_\theta=k'+\theta u$, $m_\theta=\bar k_\theta+Ek_\theta$. Then $\sup\lvert k_\theta\rvert\le1$, $\bar k_\theta\ge\sqrt{0.98}$, so $\lvert m_{\theta,x}\rvert\ge\rho:=\sqrt{0.98}-\frac1{10}>0.889$. The derivative of $N$ at $m$ is $\lvert m\rvert^{-1}P_m$, with $P_m$ the orthogonal projection to $m^\perp$ in $\mathbb R^4$. Since $\bar u$ is real, $\lvert P_{m}\bar u\rvert=\lvert\bar u\rvert \lvert\operatorname{Im}m\rvert/\lvert m\rvert\le\lvert\bar u\rvert\varepsilon/\rho$, because the imaginary part of $m_\theta$ is that of $Ek_\theta$. Therefore

```math
\sup_x\lvert u_x\rvert\le\frac1\rho\Bigl(\frac\varepsilon\rho+\varepsilon\Bigr)\sup_x\lvert u_x\rvert\le0.24\,\sup_x\lvert u_x\rvert, \tag{A.3}
```

and $u=0$. So the minimizer $k$ with real positive mean is unique. Any minimizer of $F$ is obtained from it by a left multiplication, and $h_x=k_{Ly}^{-1}k_xH_x$ is the only one with $h_{Ly}=1$. $\square$

From (A.2), the angle between $k_x$ and $1$ has sine at most $\varepsilon/\sqrt{0.98}$, hence $r(k_x)\le1.02 \varepsilon$.

## A3. Analyticity of the frame

Let $V_*$ be a field with $\varepsilon(H,V_*)<\epsilon_F$. The axial frame is a polynomial in the links, so this inequality defines an open set, on which $\overline W$ is real analytic in $V$. For $k\in(\mathbb R^4)^{\mathsf D}$ near the normalized minimizer $k_*$ define

```math
\Phi(k,V)_x=N\bigl(\operatorname{Re}\bar k+(Ek)_x\bigr).
```

It is real analytic, $\Phi(k_*,V_*)=k_*$, and by the calculation in Step 3 the derivative in $k$ at $(k_*,V_*)$ has norm at most $0.24$ in the supremum norm. The analytic implicit function theorem gives a neighbourhood of $(k_*,V_*)$ in which the solutions of $k=\Phi(k,V)$ form the graph of an analytic function $k(V)$. The normalized minimizer $k_{\min}(V)$ solves this equation. It converges to $k_*$ as $V\to V_*$: every limit point is a minimizer for $V_*$ with real mean $\ge\sqrt{0.98}$, hence equals $k_*$. So $k_{\min}(V)=k(V)$ near $V_*$, and $h_x=k_{Ly}^{-1}k_xH_x$ is analytic. This proves Theorem A.1.

*Theorem A.2.* $\sum_x\mathsf w(x-Ly)\mathsf s(X_xg^{-1})=1-\langle M,g\rangle$, with minimum $1-\lvert M\rvert$. If this is less than $\epsilon_Q\le1$, then $M\ne0$ and $g=N(M)$ is the only minimizer. $M$ is a polynomial in $V$ and the frames, and $N$ is analytic on $\mathbb H\setminus\lbrace 0\rbrace$. The condition is open.

*Theorem A.3.* Let $\theta=8(2j+6)\epsilon_j$. The loop $Ly\to x\to x'\to Ly$ that defines $W^\sigma_{xx'}$ has at most $4(\frac{n-1}2+(n-1)+\frac{n-1}2)<8(2j+6)L$ links. Since $r(e^a)\le\lvert a\rvert$ and $r$ is subadditive, $\varepsilon(H,V)<\theta<\epsilon_F$. Next $r(H_x)\le\theta/4$, so $r(h_x)\le2.04\theta+\frac14\theta\leq 2.3\theta$. The line of $L$ links contributes at most $\epsilon_j\le\theta/64$. So $r(X_x)\le4.7\theta$, and with $g=1$ the minimum in 2 is at most $\frac12(4.7\theta)^2\le11.1 \theta^2\leq\frac{11.1}{16}\epsilon_Q<\epsilon_Q$. $\square$

## A4. Holomorphic extension with a radius of order $1/L$

**Lemma A4.** Let $\epsilon'_j=\frac1{700(2j+6)}$. On the set of fields $V_e=e^{a_e}$ with $a_e\in\mathfrak{sl}(2,\mathbb C)$, $\lVert a_e\rVert<\epsilon'_j/L$, there are holomorphic functions $h_{y,x}(a)$, $Q_b(a)$ with values in $\mathrm{SL}(2,\mathbb C)$, which for $a_e\in\mathfrak{su}(2)$ are the frame and the prediction of the definition (if $\frac1{80}\leq\epsilon_F\le\frac1{10}$, $\frac1{16}\le\epsilon_Q\leq1$; for smaller thresholds, on the smaller set of Theorem A.3). Moreover $\lVert Q_b(a)-1\rVert\le0.48$, $\log Q_b$ is holomorphic, and $\lVert\log Q_b\rVert\le1$.

*Proof.* Now $\lVert\cdot\rVert$ is the operator norm on $M_2(\mathbb C)$, inverses are taken in $\mathrm{SL}(2,\mathbb C)$, and $\overline W=\operatorname{av}_\sigma W^\sigma$. By the count of links above $\lVert\overline W-1\rVert\le\delta:=e^{8(2j+6)\epsilon'_j}-1\le\frac1{80}$. Put $N(m)=m(\det m)^{-1/2}$ for $\lvert\det m-1\rvert<1$. It extends the function $N$ of A2 near $1$, and $N(\lambda m)=N(m)$ for scalars $\lambda$ near $1$. Consider

```math
\Phi(k)_x=N\bigl(\tau+(Ek)_x\bigr)=N(1+\nu_x),\qquad\tau=\tfrac12\operatorname{Tr}\bar k,\quad\nu_x=(Ek)_x/\tau,
```

on the ball $\mathcal B=\lbrace k:\sup_x\lVert k_x-1\rVert\le4\delta\rbrace$. There $\lvert\tau-1\rvert\le4\delta\le\frac1{20}$ and $\lVert\nu_x\rVert\le\delta\frac{1+4\delta}{1-4\delta}\le1.11\delta$. Write $\det(1+\nu)=1+z$, $\lvert z\rvert\le2\lVert\nu\rVert+\lVert\nu\rVert^2$. From $\lvert(1+z)^{-1/2}-1\rvert\le(1-\lvert z\rvert)^{-1/2}-1$ we get $\lVert\Phi(k)_x-1\rVert\le2.3 \delta$. So $\Phi$ maps $\mathcal B$ into itself. The derivative of $N$ at $1+\nu$ has norm at most $(1-\lvert z\rvert)^{-1/2}+(1+\lVert\nu\rVert)^2(1-\lvert z\rvert)^{-3/2}\le2.2$, because $\lvert\mathrm d\det m\rvert\le2\lVert m\rVert\lVert\mathrm dm\rVert$. The derivative of $\nu$ in the direction $u$ is at most $\bigl(\frac\delta{1-4\delta}+\frac{\delta(1+4\delta)}{(1-4\delta)^2}\bigr)\sup\lVert u\rVert\le0.03\sup\lVert u\rVert$. So $\Phi$ is a contraction with constant $0.07$. The iterates $\Phi^n(1)$ are holomorphic in $a$ and converge uniformly. The limit $k(a)$ is holomorphic and is the only fixed point in $\mathcal B$. For real $a$ the normalized minimizer is a fixed point by (A.2) and lies in $\mathcal B$ by $r(k_x)\le1.02\delta$. So it is $k(a)$.

Put $h_x=k_{Ly}^{-1}k_xH_x$. For $2\times2$ matrices of determinant one $\lVert k^{-1}-1\rVert=\lVert k-1\rVert$. So $\lVert h_x^{\pm1}-1\rVert\le(1+2.3\delta)^2(1+\delta)-1\le5.8 \delta$ and $\lVert X_x-1\rVert\le(1+5.8\delta)^2(1+\delta)-1\le13.3 \delta\leq0.17$. Hence $M=\sum\mathsf wX_x$ has $\lVert M-1\rVert\le0.17$, $\lvert\det M-1\rvert\le0.37$, and $Q_b=N(M)$ is holomorphic with $\lVert Q_b-1\rVert\le1.17 (0.63^{-1/2}-1)+0.17\leq0.48$. So $\lVert\log Q_b\rVert\le-\log(1-0.48)\le1$. For real $a$ the tests of the definition are passed: $\varepsilon<\frac1{80}$, and the minimum in A.2 is at most $\frac12 (0.17)^2<\frac1{16}$. $\square$

By Cauchy's formula the $k$-th derivative of $\log Q_b$ at $\lvert a\rvert\le\epsilon'_j/2L$ in $k$ directions with $\lvert\xi_e\rvert\le1$ is at most $C_{j,k}L^k$.

## A5. The derivative at $V=1$

For $a\in\mathfrak{su}(2)^{\rm links}$ let $a(\pi)$ be the sum of $a$ along the path $\pi$ (reversed links with the opposite sign), and $\bar a(x,x')=\operatorname{av}_\sigma a(\sigma_{xx'})$.

**Lemma A5.** $\frac{d}{d\lambda}\log Q_b(e^{\lambda a})|_{\lambda=0}=(Q_ra)_b$ with $Q_r=Q_1+d_0'\varphi$,

```math
(Q_1a)_{(y,\mu)}=\sum_x\mathsf w(x-Ly)\,a(x\to x+L\hat\mu),\qquad
(\varphi a)(y)=\sum_x\mathsf w(x-Ly)\,\lvert\mathsf D_y\rvert^{-1}\sum_{x'\in\mathsf D_y}\bigl[\bar a(x,x')-\bar a(Ly,x')\bigr].
```

Moreover $\lvert(\varphi a)(y)\rvert\le6(2j+6)L\sup_{e\subset\mathsf D_y}\lvert a_e\rvert$, and $\varphi d_0u=u(Ly)-\sum_x\mathsf w(x-Ly)u(x)$.

*Proof.* Let $h_x=\exp(\lambda\xi_x+O(\lambda^2))$, $\xi_{Ly}=0$. The first order of the equation for the minimizer is the equation of the minimizer of the quadratic part $\sum_{x,x'}\operatorname{av}_\sigma\lvert\xi_x+a(\sigma_{xx'})-\xi_{x'}\rvert^2$. Because $\bar a(x,x')=-\bar a(x',x)$, it is $\xi_x-\bar\xi+\lvert\mathsf D\rvert^{-1}\sum_{x'}\bar a(x,x')=0$, $\bar\xi$ the mean. Subtract the equation at $x=Ly$: $\xi_x=-\lvert\mathsf D\rvert^{-1}\sum_{x'}[\bar a(x,x')-\bar a(Ly,x')]$. The logarithm of $X_x$ is $\lambda(\xi_{y,x}+a(x\to x+L\hat\mu)-\xi_{y+\hat\mu,x+L\hat\mu})+O(\lambda^2)$, and that of $N(M)$ is its mean with the weights $\mathsf w$, up to $O(\lambda^2)$. With $\varphi(y)=-\sum\mathsf w(x-Ly)\xi_{y,x}$ the claim follows. The bound counts at most $4(n-1)+2(n-1)$ links. For $a=d_0u$, $\bar a(x,x')=u(x')-u(x)$. $\square$

---

# Part (b): the response of the fine field

## B0. Statement

One step $s+1\to s$, notation of ch05: $g=x_{s+1}^{-1/2}$, $t=t_{s+1}=gS$, $t'=t_s$, $b=b_s$, $j=J_{s+1}$, $P=J_s-2\geq2$, $R=J_s+1$. $C_j$ depends on $j$ (and on the fixed noise parameter $\alpha$), $C_L,c_L$ also on $L$. $o$ is the anchor of the input term, $o'$ its parent, $d(o,e)$ the distance in fine units, $\lvert\cdot\rvert_\infty$ the maximum distance. For a field $\mathsf v$ on fine links

```math
\lVert\mathsf v\rVert=\sup_e\lvert\mathsf v_e\rvert(1+d(o,e))^{-P}.
```

**Theorem B.** Assume (S1)–(S6) of §B1. Let $U=e^B$, $B=t'\mathsf y$, be in the axial gauge at $o'$ on the window $\Omega$. There is a gauge transformation of the fine field, analytic in $B$, such that the logarithms of the transformed fine links on $X$ are $t \mathsf u$ with

```math
\mathsf u=T\mathsf y+\mathsf e+\tfrac gt\,\mathsf Z, \tag{B.1}
```

* (i) $T$ is linear, $T=\frac{t'}t\mathsf A_0\mathbf 1_\Omega$, where $\mathsf A_0$ is the stationary interpolation of [`linear-flow.md`](linear-flow.md), Theorem 2. For every coarse field with $\lvert\mathsf y_{e'}\rvert\le(1+\lvert e'-o'\rvert_\infty)^P$ on $\Omega$ there is a splitting $T\mathsf y=\mathsf c+\mathsf l+\mathsf r$ on *all* fine links, with $\mathsf c$ constant, $\mathsf l$ linear in $x-o$, linear in $\mathsf y$, and

```math
\lVert\mathsf c\rVert\le\frac{C_j}L,\qquad\lVert\mathsf l\rVert\le\frac{C_j}{L^2},\qquad\lVert\mathsf r\rVert\le\frac{C_j}{L^3}. \tag{B.2}
```

This applies to $\mathsf y$ itself, for which $\lvert\mathsf y_{e'}\rvert\le5(1+\lvert e'-o'\rvert_\infty)$, and to the directions of differentiation.

* (ii) $\mathsf e$ depends on $\mathsf y$ only, and it and its derivatives up to order $R$ in directions $\lvert\mathsf y_{i,e'}\rvert\le(1+\lvert e'-o'\rvert_\infty)^P$ are at most $C_L(1+b)^{C}(t+e^{-c_Lb})$.
* (iii) $\mathsf Z_e=Z_e+\mathsf Z'_e$ with $Z_e=0$ on tree links (and $Z$ rotated by an orthogonal transformation that is fixed under the derivatives). $\mathsf Z'$ vanishes at $Z=0$, and it and its derivatives as in (ii) are at most $C_L(1+b)^Ct(1+\lvert Z_e\rvert)^2$.

The same holds for left derivatives with respect to the coarse links, $U_e\mapsto e^{\xi_e}U_e$, $\xi=t'\mathsf y_i$, in place of derivatives in $\mathsf y$: the difference is of the type of $\mathsf e$, $\mathsf Z'$.

*Use.* ch05 uses (B.2) for the arguments of the Taylor expansion of short scalars and of the two-slot coefficients, (ii) for "all other terms contain a second variation, hence a factor $t$", and (iii) for "the first order in $\mathsf Z$ is odd up to an error with a factor $t$".

## B1. The setting

All constructions are local, so we work on the lift of a window to $\mathbb Z^4$.

* **(S1) Window.** $\Omega$ is the cube of coarse sites at distance at most $\varrho$ from $o'$, $\varrho\le C_L(1+b)$, less than half of the period. On $\Omega$ the coarse plaquettes satisfy $r_p(U)\le t'$. All coarse cells that meet $X$ are at distance at least $C_*(1+b)$ from the complement of $\Omega$, with $C_*$ larger than the total range of the windows and kernels below.
* **(S2) Selection.** In every cell a tree joins the root to the other sites. All fine links in and between the cells of $\Omega$ that are not on a tree are active. $\mathcal A$ denotes the set of these links, continued to $\mathbb Z^4$.
* **(S3) Quadratic form.** $V_e=e^{a_e}\bar V_e(U)$ with $a_e=0$ on trees, $\bar V=1$ inside cells and $\bar V_e=U_b$ for every fine link $e$ from the cell of $y$ to that of $y+\hat\mu$, $b=(y,y+\hat\mu)$. The quadratic form is $\frac12\lVert\mathsf L(U)a+\mathsf f(U)\rVert^2$ with two kinds of rows:

```math
\begin{aligned}
\text{plaquettes:}\quad&\sum_{p'}(\mathsf H_{\rm g}^{1/2})^{\rm tr}(p,p')\operatorname*{av}_\sigma\operatorname{Ad}\bar V(\sigma_{pp'})\ \bigl[\log(e^a\bar V)_{p'}\bigr]_{\le1},\\
\text{coarse links:}\quad&\sqrt\alpha\ \bigl[\log\bigl(Q_b(e^a\bar V)U_b^{-1}\bigr)\bigr]_{\le1}.
\end{aligned}
```

$[\cdot]_{\le1}$ is the affine part in $a$ at $a=0$, $\mathsf H_{\rm g}$ is the metric of level $s+1$, and "tr" is the truncation of the kernel at a coarse distance between $c(1+b)$ and $C(1+b)$. The action and the noise carry the same factor $\beta$ (ch03), so the centre does not depend on $\beta$. The one-loop row and the terms of third order in $a$ are not part of the quadratic form.
* **(S4) Centre.** $\bar a_e=-(\mathsf F_O^{-1}\mathsf j|_O)_e$, where $\mathsf F=\mathsf L^{\mathsf T}\mathsf L$, $\mathsf j=\mathsf L^{\mathsf T}\mathsf f$ on active links and $O=O_e$ is the set of active links at coarse distance at most $R_b$ from $e$, $c(1+b)\le R_b\le C(1+b)$. (This is $-\mathsf W_0^\dagger\mathsf j$ in ch04. The variants $-\mathsf C\mathsf j$, $-\mathsf W_0\mathsf j$ are covered by the remark at the end of §B3.)
* **(S5) Chart.** $a=\bar a+gZ$, and $\lvert Z_e\rvert\le c_LS$ on the domain of $\chi$, with $c_L$ small.
* **(S6) Scales.** $g\le t$, $t'\le2t$, and $C_L(1+b)^{C}(t+e^{-c_Lb})\le1$ for the finitely many constants that occur. This is the delay in ch05.

All objects are covariant under gauge transformations of $U$ with values $g_c(y)$, accompanied by the fine transformation that is constant $=g_c(y)$ on the cell of $y$: it keeps the trees at $1$, maps $\bar V(U)$ to $\bar V(U^{g_c})$, and rotates $a_e$ and $Z_e$ by $\operatorname{Ad}g_c$. So we may put $U$ into the axial gauge at $o'$ on $\Omega$. This first transformation is chosen for the given $U$ and kept fixed when derivatives are taken.

**Size of $B$.** In the axial gauge a link $U_e$ at distance $d$ from $o'$ is a product of at most $3d$ conjugates of plaquettes (as in Lemma A1). So $r(U_e)\le3dt'$, and $\lvert B_e\rvert\le\frac\pi2r(U_e)\le5t'(1+d)$. On $\Omega$, $\lvert B\rvert_\Omega:=\sup_\Omega\lvert B_e\rvert\le C_L(1+b)t'$.

## B2. The splitting (B.2)

Let $\lvert\mathsf y_{e'}\rvert\le(1+\lvert e'-o'\rvert_\infty)^P$ on $\Omega$ and $\mathsf y=0$ elsewhere, $\mathsf v=\mathsf A_0\mathsf y$. By Theorem 2(a) of `linear-flow.md`, which holds for $i\le j-1$ and so for $i\le2$ (here $j\geq 4$),

```math
\lvert\nabla^i\mathsf v(x)\rvert\le C_jL^{-1-i}\sum_{y'}e^{-\kappa_j\lvert x/L-y'\rvert}(1+\lvert y'-o'\rvert)^P\le C_jL^{-1-i}\Bigl(1+\frac{\lvert x-o\rvert}L\Bigr)^P,\quad i\le2, \tag{B.3}
```

because $\lvert y'-o'\rvert\le\lvert y'-x/L\rvert+\lvert x-o\rvert/L+\frac12$. Define

```math
\mathsf c_\mu(x)=\mathsf v_\mu(o),\qquad\mathsf l_\mu(x)=\sum_\nu(x-o)_\nu(\nabla_\nu\mathsf v_\mu)(o),\qquad\mathsf r=\mathsf v-\mathsf c-\mathsf l,
```

and multiply by $t'/t\le2$ at the end. (B.3) at $x=o$ gives $\lvert\mathsf c\rvert\le C_jL^{-1}$ and $\lvert\mathsf l(x)\rvert\le C_jL^{-2}d$ with $d=\lvert x-o\rvert_\infty$. This proves the first two bounds, as $P\ge1$.

*Remainder, $d\le L$.* Write $\mathsf v(x)-\mathsf v(o)$ as a sum of unit differences along a path in the box spanned by $o,x$, and compare each with the difference at $o$. So $\lvert\mathsf r(x)\rvert\le Cd^2\sup\lvert\nabla^2\mathsf v\rvert$ over the box, up to one more layer, and this is at most $C_jL^{-3}d^2\le C_jL^{-3}(1+d)^P$, since $P\ge2$.

*Remainder, $d>L$.* Estimate the three parts separately. By (B.3) $\lvert\mathsf v(x)\rvert\le C_jL^{-1}(2d/L)^P\le C_jL^{-1-P}d^P$. Next $\lvert\mathsf c\rvert\le C_jL^{-1}\le C_jL^{-1-P}d^P$, and $\lvert\mathsf l(x)\rvert\le C_jL^{-2}d\le C_jL^{-2}L^{1-P}d^P=C_jL^{-1-P}d^P$. Since $P\ge2$, $L^{-1-P}\le L^{-3}$. $\square$

The second case is necessary, because $b\gg L$ and a support of small cover number may be much longer than $L$.

## B3. The linear part of the centre

**Lemma B1 (tree-gauge gap).** If $a=0$ on all trees, $a\in\ell^2$, then $\lVert a\rVert^2\le C_L(\lVert d_1a\rVert^2+\lVert Q_ra\rVert^2)$ on $\mathbb Z^4$.

*Proof.* Let $e\in\mathcal A$ join the cells of $y$ and $y_1$ ($y_1=y$ or $y_1=y\pm\hat\mu$). Let $\pi_e$ run along the tree from $Ly$ to $e^-$, across $e$, and along the tree to $Ly_1$. Then $a(\pi_e)=a_e$. In a box of side $C_jL$ that contains the cells and the cubes $\mathsf D_y,\mathsf D_{y_1}$ let $u(x)$ be the sum of $a$ along the coordinate path from $Ly$ to $x$ in a fixed order. As in Lemma A1, $\lvert a-d_0u\rvert\le C_L\max\lvert d_1a\rvert$ in the box. If $y_1=y$, $\pi_e$ is closed and $a_e=(a-d_0u)(\pi_e)$. If $y_1=y\pm\hat\mu$ and $b'$ is the coarse link from $y$ to $y_1$, then $(d_0u)(\pi_e)=u(Ly_1)-u(Ly)=(Q_rd_0u)_{b'}$ by Lemma A5. So $a_e-(Q_ra)_{b'}=(a-d_0u)(\pi_e)-(Q_r(a-d_0u))_{b'}$. In both cases $\lvert a_e\rvert\le\lvert(Q_ra)_{b'}\rvert+C_L\max\lvert d_1a\rvert$. Square and sum; every plaquette and every coarse link occurs at most $C_L$ times. $\square$

Let $\mathsf L^0=(\mathsf H_{\rm g}^{1/2}d_1,\sqrt\alpha Q_r)$ be the flat form *without* truncation, $\mathsf P$ the projection to $\mathcal A$, and $\mathsf F^0=\mathsf P\mathsf L^{0\mathsf T}\mathsf L^0\mathsf P$ on $\ell^2(\mathcal A)$. By Lemma B1 and Theorem 1 of `linear-flow.md` ($\mathsf H_{\rm g}\ge c_j$, exponential decay of $\mathsf H_{\rm g}^{1/2}$) there are $K,c>0$ depending on $j,L$ such that

```math
K^{-1}\le\mathsf F^0\le K,\qquad\lVert\mathsf F^0\rVert_c\le K,\qquad \lVert\mathsf F\rVert_c:=\max\Bigl(\sup_e\sum_{e'}e^{cd(e,e')}\lvert\mathsf F_{ee'}\rvert,\ \sup_{e'}\sum_{e}e^{cd(e,e')}\lvert\mathsf F_{ee'}\rvert\Bigr), \tag{B.4}
```

$d$ the coarse distance. The lower bound holds for every restriction $\mathsf F^0_O$, $O\subset\mathcal A$.

**Lemma B2.** Decrease $c$ and increase $K$ if necessary. (a) $\lVert(\mathsf F^0_O)^{-1}\rVert_c\le K$ for all $O\subset\mathcal A$. (b) Let $v$ and $w=\mathsf F^0v$ be bounded functions on $\mathcal A$. If $O$ contains all $f\in\mathcal A$ with $d(e,f)\le R$, then $\lvert v_e-((\mathsf F_O^0)^{-1}w|_O)_e\rvert\le Ke^{-cR}\sup\lvert v\rvert$.

*Proof.* (a) For $\phi(f)=d(f,e')$ and small $\mu$, $\lVert e^{\mu\phi}\mathsf F^0_Oe^{-\mu\phi}-\mathsf F^0_O\rVert\le\sup_f\sum_{f'}(e^{\mu d(f,f')}-1)\lvert\mathsf F^0_{ff'}\rvert$ (or the same with $f,f'$ exchanged) $\le C\mu K/c\le\frac12K^{-1}$. So $e^{\mu\phi}(\mathsf F_O^0)^{-1}e^{-\mu\phi}$ has norm at most $2K$, which bounds the entry $(e,e')$ of the inverse by $2Ke^{-\mu d(e,e')}$. The number of links per coarse cell is at most $C_L$, so the sums with a smaller rate converge. (b) On $O$, $\mathsf F^0_Ov|_O=w|_O-\mathsf F^0_{O,O^c}v|_{O^c}$. So the difference is $-\sum_{f\in O,f'\notin O}((\mathsf F^0_O)^{-1})_{ef}\mathsf F^0_{ff'}v_{f'}$, where $d(e,f)+d(f,f')\ge R$. $\square$

**The flat response in the tree gauge.** Let $B'=B\mathbf 1_\Omega$ and $A=\mathsf A_0B'$, a bounded field. Let $u(x)$ be minus the sum of $A$ along the tree path from the root of the cell of $x$ to $x$. Then $u$ is linear in $B'$, $u=0$ at the roots, $\sup\lvert u\rvert\le C_L\lvert B\rvert_\Omega$, and $\hat A:=A+d_0u$ vanishes on trees. Let $\bar{\mathsf v}(B')_e$ be $B'_b$ on the links between cells and $0$ inside. Put $\hat a=\hat A-\bar{\mathsf v}(B')$, a field on $\mathcal A$. By the Euler equation at the end of §8 of `linear-flow.md`, and since $d_1d_0u=0$ and $Q_rd_0u=d_0'(u|_{\rm roots})=0$,

```math
\mathsf L^{0\mathsf T}\bigl(\mathsf L^0\hat A-(0,\sqrt\alpha B')\bigr)=0,\quad\text{hence}\quad \mathsf F^0\hat a=-\mathsf j^0,\quad \mathsf j^0=\mathsf P\mathsf L^{0\mathsf T}\bigl(\mathsf L^0\bar{\mathsf v}(B')-(0,\sqrt\alpha B')\bigr). \tag{B.5}
```

**Lemma B3.** For $e$ in the cells that meet $X$, $\bar a_e$ extends to a holomorphic function of the complex field $B$ on $\lvert B\rvert_\Omega<c_L/(1+b)$, and there

```math
\bar a_e(B)=\hat a_e(B)+\zeta_e(B)+\bar a^{(2)}_e(B),\qquad\lvert\zeta_e\rvert\le C_L(1+b)^Ce^{-c_Lb}\lvert B\rvert_\Omega,\quad\lvert\bar a^{(2)}_e\rvert\le C_L(1+b)^C\lvert B\rvert_\Omega^2,
```

with $\zeta$ linear.

*Proof.* The rows that enter $\mathsf F_O(B)$ and $\mathsf j|_O$, $O=O_e$, read $B$ on $\Omega$ only, by (S1). A path of the first kind of row has at most $C_L(1+b)$ links, so $\operatorname{Ad}\bar V(\sigma)$ is holomorphic, bounded by $e^{C_L(1+b)\lvert B\rvert_\Omega}\le C$, and differs from $1$ by at most $C_L(1+b)\lvert B\rvert_\Omega$. The logarithm of a plaquette is holomorphic near $1$. For the second kind write $e^{a_e}e^{\bar{\mathsf v}_e}=e^{a'_e}$. For $\lvert a_e\rvert,\lvert\bar{\mathsf v}_e\rvert\le\epsilon'_j/8L$ we have $\lvert a'_e\rvert<\epsilon'_j/L$, so by Lemma A4 $\log(Q_b(e^a\bar V)U_b^{-1})$ is holomorphic in $(a,B)$ near $0$, on a polydisc whose size depends on $j,L$ only, and its Taylor coefficients in $a$ are controlled by Cauchy's formula. For the real fields in question the smooth branches of the definition are used, by Theorem A.3 and (S6). Consequently $\mathsf L(B)$, $\mathsf f(B)$ are holomorphic, and with (B.4)

```math
\lVert\mathsf F_O(B)-\mathsf F^0_O\rVert_{c}\le C_L(1+b)\lvert B\rvert_\Omega+C_Le^{-c_Lb},\qquad \lvert\mathsf j(B)\rvert\le C_L\lvert B\rvert_\Omega .
```

The exponential is the effect of the truncation of $\mathsf H_{\rm g}^{1/2}$. By Lemma B2(a) and a Neumann series in the norm $\lVert\cdot\rVert_c$, $\mathsf F_O(B)^{-1}$ exists, is holomorphic and bounded by $2K$ if $c_L$ is small and $b\ge b_L$. So $\bar a_e(B)$ is holomorphic and at most $C_L\lvert B\rvert_\Omega$; $\bar a_e(0)=0$ because $\mathsf f(0)=0$.

The terms of order $\ge2$ are at most $C_L(1+b)^2\lvert B\rvert^2_\Omega$ on half the polydisc, by Cauchy's formula on the complex line through $B$. The linear part is $-((\mathsf F_O^{0,\rm tr})^{-1}\mathsf j^{0,\rm tr}|_O)_e$. Here the linear part of $\mathsf f$ at $B=0$ is the truncated version of $\mathsf L^0\bar{\mathsf v}(B)-(0,\sqrt\alpha B)$: the transports contribute only to second order since $\mathsf f(0)=0$; $\log(\bar V)_p=d_1\bar{\mathsf v}(B)+O(B^2)$; and Lemma A5 gives $\log(Q_b(\bar V)U_b^{-1})=(Q_r\bar{\mathsf v}(B))_b-B_b+O(B^2)$. Removing the truncations changes the linear part by at most $C_Le^{-c_Lb}\lvert B\rvert_\Omega$. By Lemma B2(b), applied to $v=\hat a$ and (B.5), $-((\mathsf F_O^0)^{-1}\mathsf j^0|_O)_e$ differs from $\hat a_e$ by at most $Ke^{-cR_b}\sup\lvert\hat a\rvert\le C_Le^{-c_Lb}\lvert B\rvert_\Omega$. $\square$

*Remark (other forms of the centre).* Let $O\subset O''$ be sets of active links and let $O$ contain the ball of radius $R$ around $e'$ in $\mathcal A$. The column $e'$ of $\mathsf F_{O''}^{-1}-(\mathsf F_O^{-1}\oplus0)$ is $-\mathsf F_{O''}^{-1}$ applied to the vector $f'\mapsto\sum_{f\in O}\mathsf F_{f'f}(\mathsf F_O^{-1})_{fe'}$, $f'\in O''\setminus O$, which is at most $Ke^{-cR}$. So $-\mathsf W_0\mathsf j$, whose entry at $e$ uses the windows of all $e'$ with $d(e,e')\le R_b$, and $-\mathsf C\mathsf j=-\frac12(\mathsf W_0+\mathsf W_0^\dagger)\mathsf j$ differ from (S4) by holomorphic functions of $B$ that vanish at $0$ and are at most $C_L(1+b)^Ce^{-c_Lb}\lvert B\rvert_\Omega$, provided $C_*$ in (S1) covers a window of radius $2R_b$. Such a term can be added to $\zeta+\bar a^{(2)}$ without any change below.

## B4. Proof of Theorem B

Apply to the fine field, after the axial gauge transformation of §B1, the gauge transformation $x\mapsto e^{u(x)}$ with $u=u(B)$ from §B3. On a link $e$ of the cells that meet $X$

```math
V'_e=e^{u(e^-)}\,e^{\bar a_e(B)+gZ_e}\,e^{\bar{\mathsf v}_e(B)}\,e^{-u(e^+)} .
```

By the Baker–Campbell–Hausdorff formula $\log V'_e=\Lambda(u(e^-),\bar a_e+gZ_e,\bar{\mathsf v}_e,u(e^+))$ with a function $\Lambda$ that is holomorphic if all arguments are at most a constant $c_0$, with linear part $u(e^-)+\bar a_e+gZ_e+\bar{\mathsf v}_e-u(e^+)$ and a remainder $\Lambda_2$ that vanishes to second order. By (S5), (S6) the arguments are small: $\lvert gZ_e\rvert\le c_LgS=c_Lt$, and the others are at most $C_L\lvert B\rvert_\Omega$. By Lemma B3 and $\hat a+\bar{\mathsf v}-d_0u=\hat A-d_0u=\mathsf A_0B'$ the linear part equals

```math
(\mathsf A_0B')_e+\zeta_e(B)+\bar a_e^{(2)}(B)+gZ_e .
```

Divide by $t$ and put $B=t'\mathsf y$. This is (B.1) with $T\mathsf y=\frac{t'}t\mathsf A_0(\mathsf y\mathbf 1_\Omega)$,

```math
\mathsf e=\frac1t\bigl[\zeta+\bar a^{(2)}+\Lambda_2|_{Z=0}\bigr],\qquad \mathsf Z=Z+\frac1g\bigl[\Lambda_2-\Lambda_2|_{Z=0}\bigr].
```

(i) was proved in §B2; §B1 gives the size of $\mathsf y$, and $P\ge1$.

(ii) Let $\mathsf y_1,\dots,\mathsf y_k$, $k\le R$, be directions as in (ii) and consider $B(\sigma)=t'(\mathsf y+\sum\sigma_i\mathsf y_i)$ for complex $\lvert\sigma_i\rvert\le1$. Then $\lvert B(\sigma)\rvert_\Omega\le C_L(1+b)^Ct'\le2C_L(1+b)^Ct$, which by (S6) is inside all domains. There $\lvert\bar a^{(2)}\rvert+\lvert\Lambda_2|_{Z=0}\rvert\le C_L(1+b)^Ct^2$ and $\lvert\zeta\rvert\le C_L(1+b)^Ce^{-c_Lb}t$. So $\lvert\mathsf e\rvert\le C_L(1+b)^C(t+e^{-c_Lb})$ on the polydisc, and by Cauchy's formula the mixed derivative at $\sigma=0$ has the same bound. The weight in $\lVert\cdot\rVert$ is at most one.

(iii) On the same polydisc, since $\Lambda_2$ vanishes to second order,

```math
\frac1g\bigl\lvert\Lambda_2-\Lambda_2|_{Z=0}\bigr\rvert\le\frac Cg\bigl(\lvert u\rvert+\lvert\bar a\rvert+\lvert\bar{\mathsf v}\rvert+g\lvert Z_e\rvert\bigr)g\lvert Z_e\rvert\le C_L(1+b)^Ct\lvert Z_e\rvert+Cg\lvert Z_e\rvert^2,
```

and $g\le t$. Use Cauchy's formula again.

*Left derivatives.* For $U(\sigma)=\bigl(\prod_ie^{\sigma_it'\mathsf y_i}\bigr)e^{t'\mathsf y}$ the logarithm is $t'(\mathsf y+\sum\sigma_i\mathsf y_i)$ plus a holomorphic function that is at most $C_L(1+b)^Ct^2$ for $\lvert\sigma_i\rvert\le1$, by the Baker–Campbell–Hausdorff formula. Inserted in $T$ and divided by $t$ it gives a term of the size of $\mathsf e$, and it does not change the estimates of $\mathsf e$ and $\mathsf Z'$. $\square$

## Numerical checks

A two-dimensional version of the definition ($L=3$, $j=2$, cubes of side 7, two orders) was programmed. (i) The numerical derivative of $Q_b$ at $V=1$ for random $a$ agrees with Lemma A5 in all eight printed decimals. (ii) $Q_b$ is gauge covariant to $10^{-15}$. (iii) From random starting points the minimization of $F$ led to the same normalized frame in all trials, to $10^{-15}$, even for $\varepsilon=0.2$. (iv) The observed contraction factors, for real and for complex fields, are below $0.02$; the bounds $0.24$ and $0.07$ are safe. (v) The multiplicity in Lemma A1 was counted for $n=3$ in four dimensions: at most $108\le n^5=243$. These checks are not part of the proof.
