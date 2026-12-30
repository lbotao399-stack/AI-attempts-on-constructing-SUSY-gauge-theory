# The fluctuation form and the energy near seeds

**Status.**

| statement | status |
|---|---|
| `lem:ch4-slicegap` (ch04) | checked; correct. Re-proved in the covariant form that is needed (Lemma 1) |
| `in:ch4-precision` (ch04), hypothesis **(F)** of `expansion.md` | **proved** (Theorem 1), with the powers $t^k$, for the rows written out in §1. That these rows are the quadratic part of the action is hypothesis (A), not proved here |
| `ext:ch5-energy` (ch05), literal form (no subtraction) | proved for clusters without bad fine plaquette, from (A) (Proposition 2). It does not suffice for the expansion |
| hypothesis **(E)** of `expansion.md`, lower bound | **false as stated** if bad fine plaquettes occur, already at the first step (Proposition 3). **Proved** for all clusters without bad fine plaquette (Theorem 2), from (A), (C) and the positive form (S) of the action, with the thresholds widened as in §3.1 |
| (E), bound of the derivatives | proved for all clusters (Proposition 4) |
| (E) near bad fine plaquettes | **open**; §6 says what has to be changed and what has to be proved |

No use is made of the November 2026 manuscript. Besides the companion files [linear-flow.md](linear-flow.md), [predictor.md](predictor.md), [expansion.md](expansion.md), only standard analysis is used.

**Constants.** $C_j,c_j$ depend on the smoothing index $j$ and on $\alpha$; $C_L,c_L$ also on $L$ (and on the fixed order $R$). $p$ is as in `expansion.md` §0.3: any quantity $0\le p\le C'(1+b+S)^{C'}$. $t=gS$, $t\le t'\le2t$. Cells, slices, $\bar V(U)$, tests and seeds are those of `expansion.md` §§4, 6.2.

## 0. What the later text uses

1. ch04, Theorem `thm:fluct`, and `expansion.md` Prop. 4.2: $K_0^{-1}\le\mathsf F\le K_0$, exponential decay, for *every* set of active links near which $U$ is unflagged. The constants may depend on $L$.
2. `expansion.md` Prop. 4.2(ii), 4.5, Theorem 7.4: derivatives of order $k\le R+2$ of $\mathsf F,\mathsf j$ in directions of size $t$ are $O(p\,t^k)$. The old text states $K_0t$ for all orders, which is not enough for $k\ge2$.
3. ch05, `prop:ch5-large`, and `expansion.md` Theorem 7.4, step 2: the *difference* $\mathcal E_i$ between the fine action with noise and the coarse comparison action near a cluster of $m_i$ seeds is at least $c_Lt^2m_i$ up to small errors. The unsubtracted bound is not used anywhere by itself.

## 1. The rows

Let $\mathsf H$ be the metric of level $s+1$ (`linear-flow.md`, Theorem 1; called $\mathsf H_{\rm g}$ there), $c_j\le\mathsf H\le C_j$. Put $c_{\rm d}=\frac12c_j$ and $\ell=(\mathsf H-c_{\rm d})^{1/2}$. On real momenta $\mathsf H-c_{\rm d}\ge\frac12c_j$, and $\mathsf H$ is analytic in a strip with bounded gradient. So in a smaller strip, depending on $j,\alpha$, $\operatorname{Re}(\mathsf H-c_{\rm d})\ge\frac14c_j$ and $\ell$ is analytic and bounded. Its kernel satisfies $\lvert\ell(p,p')\rvert\le C_je^{-\kappa_jd(p,p')}$, and

```math
\langle k,\mathsf Hk\rangle=c_{\rm d}\lVert k\rVert^2+\lVert\ell k\rVert^2. \tag{1}
```

*Fields.* Fix a slice, i.e. an order of the axes for each cell. $\bar V=\bar V(U)$ is $1$ on links inside cells and $U_b$ on links that cross from the cell of $y$ to that of $y+\hat\mu$, $b=(y,y+\hat\mu)$. The plaquettes of $\bar V$ are $1$ or $U_P$ with a coarse plaquette $P$. Let $\mathfrak a$ be a set of non-tree links (the active links), $V_e=e^{a_e}\bar V_e$ for non-tree links, $a_e=0$ on tree links. Links not in $\mathfrak a$ are frozen: their $a_e$ is given.

*Rows.* For a fine plaquette $p$ let $(D_Ua)_p=\frac{d}{d\sigma}\log\bigl[(e^{\sigma a}\bar V)_p\bar V_p^{-1}\bigr]_{\sigma=0}$, a sum of four terms $\pm\mathrm{Ad}(\cdot)a_e$ with transports of $\bar V$ along at most three links. For a coarse link let $(Q_Ua)_b=\frac{d}{d\sigma}\log\bigl[Q_b(e^{\sigma a}\bar V)Q_b(\bar V)^{-1}\bigr]_{\sigma=0}$. For $p,p'$ let $\gamma_{pp'}$ be a fixed shortest path (one for each difference and pair of orientations). Let $\ell^b$ be $\ell$ with the entries $d(p,p')>b/4$ (coarse units) deleted. The rows are

```math
\begin{aligned}
x^{\rm d}_p&=\sqrt{c_{\rm d}}\,\bigl[(D_Ua)_p+k(\bar V_p)\bigr],\\
x^{\ell}_p&=\textstyle\sum_{p'}\ell^b(p,p')\,\mathrm{Ad}(\bar V(\gamma_{pp'}))\bigl[(D_Ua)_{p'}+k(\bar V_{p'})\bigr],\\
x^{\rm n}_b&=\sqrt\alpha\,\bigl[\log(U_bQ_b(\bar V)^{-1})-(Q_Ua)_b\bigr],
\end{aligned}\tag{2}
```

$k(g)=\frac12(g-g^\dagger)$, and only the rows that contain an active link are kept. We write $x=\mathsf La+\mathsf f$, where the frozen links are counted in $\mathsf f$, and $\mathsf F=\mathsf L^\dagger\mathsf L$, $\mathsf j=\mathsf L^\dagger\mathsf f$ on $\mathbb R^{3\mathfrak a}$. (In ch04 $\mathsf F$ is continued by $1-P$ to all links. This changes nothing below.) At $U=1$ and without frozen links, $\frac12\lVert x\rVert^2$ is the quadratic part of $\mathcal T$ by (1) and $\log\bar V_p=d_1(\cdot)$, up to the cut of $\ell$, which costs $C_Le^{-c_Lb}$ in row sums and stands to the left of $d_1$.

*Remark.* If another text prefers the rows $\mathsf H^{1/2}$ in place of the pair $(\sqrt{c_{\rm d}},\ell)$, then (3) below is lost for an arbitrary set of rows. The split (1) is what makes the lower bound independent of the choice of $\mathfrak a$ and of the cut.

## 2. The fluctuation form

**Small field condition.** For $\mathsf K\ge1$ let $\mathcal G_{\mathsf K}(\mathfrak a)$ be the set of $U$ such that $r_P(U)\le\mathsf Kt$ for all $P$ within distance $b$ of $\mathfrak a$, and $\lvert a_e\rvert\le\mathsf Kt$ for the frozen links read by the rows. The case of `expansion.md` (F) is $\mathsf K=\max(2,2C_1)$. The larger $\mathsf K$ are needed in §5.

**Lemma 1 (covariant slice gap).** There are $\rho_0=\rho_0(j)$, $C_L$ and $t_0=t_0(j,L,\mathsf K)$ such that for $t\le t_0$, $U\in\mathcal G_{\mathsf K}(\mathfrak a)$, every $a$ supported on $\mathfrak a$ and every $e\in\mathfrak a$

```math
\lvert a_e\rvert\le C_L\Bigl(\max_{p\in\mathsf B_e}\lvert(D_Ua)_p\rvert+\lvert(Q_Ua)_{b(e)}\rvert\Bigr)+C_L\mathsf Kt\max_{e'\in\mathsf B_e}\lvert a_{e'}\rvert . \tag{3}
```

$\mathsf B_e$ is the box of coarse radius $\rho_0$ around $e$; the second term is present only if $e$ crosses between cells, along $b(e)$.

*Proof.* *Flat case*, $U=1$, where $D_U=d_1$ and $Q_U=Q_r$. Let $e$ lie in a cell. The tree path to one end of $e$, $e$, and the tree path back form a closed path in the cell, and all links of it but $e$ have $a=0$. So $a_e$ is a sum of at most $CL^2$ values of $d_1a$. Let $e$ cross from $y$ to $y+\hat\mu$, and let $\pi_e$ be the path root – tree – $e$ – tree – root; $a(\pi_e)=a_e$. Let $a'=a+d_0u$ be the axial gauge in the box with centre $Ly$, $u(Ly)=0$. Then $\lvert a'\rvert\le C_L\max\lvert d_1a\rvert$ in the box. Both $a(\pi_e)$ and $(Q_ra)_b$ change by $u(Ly+L\hat\mu)-u(Ly)$ under $a\mapsto a'$, since $Q_rd_0u=d_0'(u|_{\rm roots})$ (`predictor.md`, Lemma A5). So

```math
\lvert a_e-(Q_ra)_b\rvert=\lvert a'(\pi_e)-(Q_ra')_b\rvert\le C_L\max_{\mathsf B_e}\lvert d_1a\rvert .
```

This is `lem:ch4-slicegap`, in pointwise form.

*General $U$.* Let $o$ be a coarse site next to $e$ and $g$ the coarse gauge transformation to the axial gauge at $o$ in the box. Continue $g$ to the fine lattice, constant on cells. Then $\bar V(U)^g=\bar V(U^g)$, the slice is preserved, and $a_e$, $(D_Ua)_p$, $(Q_Ua)_b$ are rotated by adjoint matrices, because $Q_b$ is gauge covariant. So we may assume $\lvert\log U_b\rvert\le C\mathsf Kt$ in the box. For small $t$ the field $\bar V$ is in the domain of `predictor.md`, Lemma A4, where $\log Q_b$ is holomorphic in the logarithms of the links, with radius $c_L$. Hence the coefficients of $D_U-d_1$ and $Q_U-Q_r$ are at most $C_L\mathsf Kt$. Insert this in the flat inequality. $\square$

**Theorem 1 (`in:ch4-precision`; hypothesis (F)).** For every $\mathsf K$ there are $K_0,c_0$ depending on $j,\alpha,L$ only, $t_0=t_0(j,L,\mathsf K,R)$ and $C_{L,\mathsf K,R}$ such that for $t\le t_0$, $b\ge4\rho_0$, every slice, every set $\mathfrak a$ of non-tree links and $U\in\mathcal G_{\mathsf K}(\mathfrak a)$:

(i) $K_0^{-1}\le\mathsf F\le K_0$.

(ii) $\sup_e\sum_{e'}\lvert\mathsf F_{ee'}\rvert e^{c_0d(e,e')}\le K_0$, and $\lvert\mathsf f_r\rvert,\lvert\mathsf j_e\rvert\le C_{L,\mathsf K}t$.

(iii) $\mathsf F_{ee'}$ and $\mathsf j_e$ read links within distance $b$ of $e$, and $\mathsf F_{ee'}=0$ for $d(e,e')>b$.

(iv) Let $1\le k\le R+2$ and let $\xi_1,\dots,\xi_k$ be directions with $\lvert\xi_{i,b}\rvert\le t$ on the links read. For $U(\sigma)=\prod_ie^{\sigma_i\xi_i}U$ the mixed derivative at $\sigma=0$ satisfies

```math
\sup_e\sum_{e'}\lvert\partial^k\mathsf F_{ee'}\rvert e^{c_0d(e,e')}\le C_{L,\mathsf K,R}\,t^k,\qquad \lvert\partial^k\mathsf f_r\rvert+\lvert\partial^k\mathsf j_e\rvert\le C_{L,\mathsf K,R}\,t^k .
```

The constants do not depend on the level, the number of levels, the period, the slice or $\mathfrak a$.

*Proof.* (i) The rows $x^{\rm d}_p$, $x^{\rm n}_b$ which are not kept contain no active link, so they vanish on $a$ supported on $\mathfrak a$. By (3), $\lvert a_e\rvert^2\le C_L\sum_{p\in\mathsf B_e}\lvert D_Ua\rvert_p^2+C_L\lvert Q_Ua\rvert^2_{b(e)}+C_L\mathsf K^2t^2\sum_{\mathsf B_e}\lvert a\rvert^2$. Sum over $e$. Each row and each link occurs at most $C_L$ times. So

```math
\lVert a\rVert^2\le C_L\bigl(c_{\rm d}^{-1}+\alpha^{-1}\bigr)\langle a,\mathsf Fa\rangle+C_L\mathsf K^2t^2\lVert a\rVert^2,
```

and for small $t$ the last term is at most $\frac12\lVert a\rVert^2$. The upper bound follows from (ii) and Schur's test.

(ii) The matrices of $D_U$ and $Q_U$ have finite range and entries at most $C_L$ (for $Q_U$ by the holomorphy just quoted). $\ell^b$ decays exponentially, transports are isometries. So $\mathsf L$ has weighted row and column sums at most $C_L$, with a rate depending on $j$, and $\mathsf F=\mathsf L^\dagger\mathsf L$ too. Further $\lvert k(U_P)\rvert\le r_P(U)\le\mathsf Kt$. In the axial gauge at $y$, $U_b$ and $Q_b(\bar V)$ have logarithms $O(\mathsf Kt)$, so $\lvert\log(U_bQ_b(\bar V)^{-1})\rvert\le C_L\mathsf Kt$. The frozen links contribute $C_L\mathsf Kt$.

(iii) A row reads links within $b/4+C_j\le b/2$ of its base point.

(iv) A transport along a path that contains $n$ crossing links is a product of $n$ group elements $U_b^{\pm1}$; its $k$-th derivative is bounded by $(2nt)^k$. So the $k$-th derivative of $\ell^b(p,p')\mathrm{Ad}(\bar V(\gamma_{pp'}))$ is at most $C_je^{-\kappa_jd}(C(1+d)t)^k\le C_{j,k}t^ke^{-\kappa_jd/2}$. The coefficients of $D_U$ are of the same type with $n\le3$. For $k\ge1$ the $k$-th derivative of $k(U_P)$ is at most $(8t)^k$. For $Q_U$ and $\log(U_bQ_b(\bar V)^{-1})$ apply the gauge transformation of Lemma 1, *computed from $U=U(0)$ and kept fixed*; the directions are rotated and keep their size. In this gauge both are holomorphic functions, bounded by $C_L$, of the logarithms of finitely many $U_b$ in a polydisc of radius $c_L$, and these logarithms are $O(\mathsf Kt)$. By Cauchy's formula the $k$-th derivatives in directions of size $t$ are at most $C_{L,k}t^k$. The Leibniz rule for $\mathsf L^\dagger\mathsf L$ and $\mathsf L^\dagger\mathsf f$ gives (iv). $\square$

*Remarks.* 1. (F) of `expansion.md` asks for $p\,t^k$; there is no loss in $b$ or $S$ here. 2. For directions $\lvert\xi_b\rvert\le t(1+d(o,b))^P$ the same proof gives the factor $(1+d(o,e))^{kP}$, since $1+d(o,b)\le(1+d(o,e))(1+d(e,b))$ and powers of $d(e,b)$ are paid by the decay. 3. The windows $\mathsf C$ of `expansion.md` (4.1) then satisfy Prop. 4.2 there also for $U\in\mathcal G_{\mathsf K}$, with constants depending on $\mathsf K$.

## 3. The action near seeds

### 3.1 Hypotheses

(A), (C), (E) are the hypotheses of `expansion.md` §§3, 6.3. There they are formulated with the thresholds of good fields. Below we also need fields whose plaquettes are larger by a constant factor. We therefore assume:

**(A$_{\mathsf K}$)** (3.1), (3.2) of `expansion.md` hold with the rows (2), for every set $\mathfrak a$, if $\lvert a_e\rvert\le\mathsf Kt$ on all links read, $r_p(V)\le\mathsf Kt$ and $r_P(U)\le\mathsf Kt$, where the terms $S_X(V)$ are taken without the mask $1[X\cap\mathrm{Bad}(V)=\emptyset]$; $p$ may depend on $\mathsf K$.

**(C$_{\mathsf K}$)** For a cluster of $\mathrm{Bad}(U)$ such that $r_P(U)\le\mathsf Kt$ within distance $60b$, up to $p\,(t^3+te^{-c_Lb})$ times its number of sites,

```math
\varrho(U)=-\sum_{r}\kappa^\emptyset_r(U)+\sum_XS_X(U),
```

the sums over the $r$ and $X$ belonging to this cluster that are *omitted* in (C) because $\mathrm{ball}(r,30b)$, respectively $X$, meets $\mathrm{Bad}(U)$. Here $\kappa_r^\emptyset$ is defined without the flag condition, by Remark 3.

(A), (C) are statements about finite Taylor expansions of analytic functions at the flat field. The numbers $2C_1,\frac34$ play no role in them, so I expect that any proof of (A), (C) gives (A$_{\mathsf K}$), (C$_{\mathsf K}$). In (C$_{\mathsf K}$) one just writes the identity (C) without masks, which is an identity of local functions, and moves the masked terms to $\varrho$; the omitted $c_X$ are $p\,t^3$. **Whoever proves (A) and (C) should state them in this form.**

**(S)** *Positive form.* For $U$ as in (C$_{\mathsf K}$), and $n_{\rm P}$ the number of bad plaquettes of the cluster,

```math
\sum_{X\cap\mathrm{Bad}(U)\ne\emptyset}S_X(U)\ \ge\ c_S\sum_{P\ \rm bad}r_P(U)^2-p\,(t^3+te^{-c_Lb})\,n_{\rm P},\qquad \sup_x\sum_{X\ni x}\lvert S_X(U)\rvert1[X\cap\mathrm{Bad}(U)=\emptyset]\le C_St^2 , \tag{4}
```

with $c_S,C_S>0$ depending on $j,L$ only. The first sum is over the $X$ belonging to the cluster, and the second bound holds for all $U$.

(S) depends on how the action is split into terms $S_X$. The following splitting has the property.

**Lemma 2.** Let the quadratic part of $S_{\rm cl}$ be written, with a radius $R_0$, as

```math
\sum_P\tfrac12c_{\rm d}\lvert k_P\rvert^2+\sum_P\tfrac12\lvert(\ell^{R_0}k)_P\rvert^2+\sum_{P',P''}\epsilon(P',P'')\langle k_{P'},\mathrm{Ad}(U(\gamma_{P'P''}))k_{P''}\rangle ,\qquad k_P=k(U_P), \tag{5}
```

$\ell^{R_0}$ the part of $\ell$ of range $R_0$ (transported), and $\epsilon$ what is left. Let the supports be: the corners of $P$; $\mathrm{ball}(P,R_0+1)$; $\mathrm{ball}(P',d(P',P'')+1)$. Let all other terms be $p\,(t^3+te^{-c_Lb})$ in the norm (3.2). Then (S) holds if $R_0\ge R_0(j)$.

*Proof.* $\lvert\epsilon\rvert$ is bounded by $\ell^{R_0}$, $\ell-\ell^{R_0}$ and their products: $\sum_{P''}\lvert\epsilon(P',P'')\rvert e^{cd(P',P'')}\le\varepsilon_0=C_je^{-cR_0}$, $c=\frac14\kappa_j$, and the same with $P',P''$ exchanged. The omitted terms of the first kind are those of the bad plaquettes at least; those of the second kind are $\ge0$. For the third kind use $\lvert k_{P'}\rvert\lvert k_{P''}\rvert\le\frac12(\lvert k_{P'}\rvert^2+\lvert k_{P''}\rvert^2)$. If the support meets $\mathrm{Bad}(U)$, then $d(P',P'')\ge d(P',\mathrm{Bad})-1$ and $d(P',P'')\ge\frac12(d(P'',\mathrm{Bad})-1)$. So these terms are at most $C\varepsilon_0\sum_{P'}\lvert k_{P'}\rvert^2e^{-cd(P',\mathrm{Bad})/2}$. The good $P'$ contribute at most $C_j\varepsilon_0t'^2\cdot4n_{\rm P}\le4C_j\varepsilon_0\sum_{\rm bad}r_P^2$. Since $\lvert k_P\rvert^2=r_P^2(1-\frac14r_P^2)$, the sum is at least $(\frac12c_{\rm d}-C_j\varepsilon_0)\sum_{\rm bad}r_P^2$ up to $O(t^4)$ per plaquette. Choose $R_0$. The second bound of (4) is clear from (5), because all $\lvert k_P\rvert\le t'$ in an unmasked term. $\square$

### 3.2 The unsubtracted bound

**Proposition 2.** Let $D_i$ be a cluster with $m_i$ seeds, let all fine plaquettes within $60b$ of $D_i$ be good and all noises there satisfy $r(U_bQ_b(V)^{-1})\le\mathsf W_1t$. Assume (A$_{\mathsf K}$) for $\mathsf K=\mathsf K(j,L,\mathsf W_1)$. Then the sum of the terms of $\mathcal T$ near $D_i$ equals $\frac12\sum_r\lvert x_r\rvert^2$, with rows (2) evaluated at the actual field, up to $p\,(t^3+te^{-c_Lb})m_i$, and it is at least $c_Lt^2m_i-p\,(t^3+te^{-c_Lb})m_i$.

*Proof.* By `expansion.md` Lemma 4.1 (the same proof with thresholds $t,\mathsf W_1t$) $\lvert a_e\rvert\le\mathsf Kt$ for all non-tree links. In the axial gauge of $V$ at a root all links and all $Q_b(V)$ in a box are $O(C_Lt)$, so also $U_b$ and $r_P(U)\le\mathsf Kt$; more precisely $r_P(U)\le C_L(\max r_p(V)+\max r(U_bQ_b^{-1}))$, maxima over a box of radius $\rho_0$. The first statement is (A$_{\mathsf K}$) for the set of all non-tree links near $D_i$; there are at most $C_L(1+b)^4m_i$ sites. For the second: a failed plaquette test gives $\lvert x^{\rm d}_p\rvert\ge\sqrt{c_{\rm d}}\delta t-p\,t^2$, a failed noise test $\lvert x^{\rm n}_b\rvert\ge\sqrt\alpha\mathsf Wt-p\,t^2$. A coarse plaquette with $r_P(U)>t'$ forces $r_p(V)\ge c_Lt$ or a noise $\ge c_Lt$ in the box. Each row is used by at most $C_L$ seeds. $\square$

This is `ext:ch5-energy`, with the comparison with the affine part. It is not what the expansion needs, because $\sum\kappa_r^\emptyset$ near $D_i$ can be of order $(1+b)^4t^2m_i$.

## 4. (E) is false for rough fine fields if the action is masked

**Proposition 3.** Let $s+1=N$ and $S_{{\rm cl},N}(V)=\sum_p\frac12r_p(V)^21[X_p\cap\mathrm{Bad}(V)=\emptyset]$ as in `expansion.md`, Lemma 3.1. There are fields $U,V$, allowed in (E), with $m_i\ge1$ and $\mathcal E_i=0$ for all $y\ge y_0$. So (E) does not hold.

*Proof.* Let $U=1$. Let $\Lambda$ be a cube of coarse side $n$, and let $V=\exp(\theta_eX)$, $\lvert X\rvert=1$, $\theta$ real and supported on the links inside $\Lambda$. For $\lvert\theta\rvert\le\epsilon_j/L$, $Q_b(V)=\exp(q_b(\theta)X)$ with $q_b$ real analytic: all transports commute, so by uniqueness of the minimizers and covariance under rotations about $X$, $Q_b$ commutes with $e^{\sigma X}$ and is close to $1$. Covariance under a constant rotation that maps $X$ to $-X$ gives $q_b(-\theta)=-q_b(\theta)$. Only $n_0\le4(n+C_j)^4$ coarse links can have $q_b\ne0$. The linear space of $\theta$ modulo $\ker d_1$ has dimension at least $4(nL-1)(nL)^3-(nL)^4$ (links minus sites of $\Lambda$). For $n$ large (depending on $j$; $L\ge3$) this exceeds $n_0$. Let $E$ be a complement of $\ker d_1$ and $\Sigma$ the sphere of radius $\epsilon$ in $E$, $\epsilon$ small and fixed. The map $\theta\mapsto(q_b(\theta))_b$ from $\Sigma$ to $\mathbb R^{n_0}$ is continuous and odd. By the Borsuk–Ulam theorem it has a zero $\theta_*$, because $\dim\Sigma\ge n_0$.

For $V=\exp(\theta_*X)$ all noises are zero, and $d_1\theta_*\ne0$. This field does not depend on $y$. Let $y\to\infty$. Then $t\to0$, and all plaquettes with $r_p(V)\ne0$ (finitely many, at least one) are bad for $y\ge y_0$. All seeds are near $\Lambda$; they form one cluster $D_i$ with $m_i\ge1$, and all other tests have the value $\theta_q=1$. Terms $\frac12r_p^2$ with $r_p\ne0$ are masked, the others are zero. Active links are at distance $\ge20b$ from $D_i$; the rows that contain them have $\mathsf f=0$, so $\bar a=0$ and $\kappa^D_r=0$. Also $\kappa^\emptyset_r(1)=0$, and there is no $\varrho$ as $U$ has no flags. Hence $\mathcal E_i=0$, while the right side of (E) is $(c_Lt^2-C_L(1+b)^C(t^3+te^{-c_Lb}))m_i>0$. $\square$

What is true in general is only $\mathcal E_i\ge-p\,t^2m_i$: the $\kappa_r^D$ and the noise are nonnegative, $\sum\lvert S_X\rvert$ is bounded by (3.2) in the at most $C_L(1+b)^4m_i$ sites near $D_i$, and by (C) the subtracted terms are $S_{{\rm cl},s}(U)+\sum c_X$ near $D_i$.

The reason is simple. The mask removes the action where the field is rough. So a bad fine plaquette is not suppressed by $S_{\rm cl,s+1}$. Its suppression must come from another factor of the density. See §6.

## 5. (E) for clusters without bad fine plaquette

**Theorem 2.** Assume (P), (L), (A$_{\mathsf K}$), (C$_{\mathsf K}$), (S) for the constant $\mathsf K=\mathsf K(j,L)$ of the proof, $\mathsf W\ge\mathsf W(j)$, $L\ge L(j)$ and $y\ge y_0$. Let $D_i$ be a cluster, and let $U,V$ be as in (E). If all fine plaquettes within $60b$ of $D_i$ are good, $r_p(V)\le t$, then

```math
\mathcal E_i\ge c_Lt^2m_i-C_L(1+b+S)^{C}(t^3+te^{-c_Lb})\,m_i .
```

There is no condition on $U$ or on the size of the noise in $D_i$.

The factor $(1+b+S)^C$ in place of $(1+b)^C$ is that of $p$. It is harmless: $\beta p\,t^3\le p\,g$ in `expansion.md` (7.4).

*Proof.* We abbreviate errors $p\,(t^3+te^{-c_Lb})m_i$ by $\mathrm{Err}$. By (C), with the $c_X$ near $D_i$ of total size Err,

```math
\mathcal E_i=\sum_{d(r,D_i)\le40b}\kappa_r^D+\{\text{frozen terms of }\mathcal T\}-\Sigma_i(U)+\mathrm{Err}, \tag{6}
```

where $\Sigma_i(U)$ is what (E) subtracts. For two coarse fields that differ only on links in $D_i$, the difference of the $\Sigma_i$ is the difference of the masked actions $S_{{\rm cl},s}$, up to Err.

**Case I: all noises of $D_i$ are at most $\mathsf W_1t$.** $\mathsf W_1=\mathsf W_1(j,L)$ will be chosen in Case II. As in Proposition 2, $\lvert a_e\rvert\le\mathsf Kt$ and $r_P(U)\le\mathsf Kt$ within $55b$ of $D_i$, with $\mathsf K=\mathsf K(j,L)$. All $\kappa_r^\emptyset(U)$ and the centre $\hat a=\bar a^\emptyset(U)=-\mathsf C\mathsf j$, computed with all links near $D_i$ active, exist by Theorem 1. By (C$_{\mathsf K}$)

```math
\mathcal E_i=\sum_{d(r,D_i)\le40b}(\kappa^D_r-\kappa_r^\emptyset)+\{\text{frozen terms}\}+\sum_{X\cap\mathrm{Bad}(U)\ne\emptyset}S_X(U)+\mathrm{Err}. \tag{7}
```

*Step 1: the square.* Let $a^D$ be equal to the actual $a$ on frozen links and to $\bar a^D$ on active links. The frozen terms of $\mathcal T$ are $\frac12\lvert x_r(a^D)\rvert^2$, summed over the rows (2) without active link, plus Err: subtract (A$_{\mathsf K}$) for the active set from (A$_{\mathsf K}$) for the set of all non-tree links near $D_i$; both have the same rows (2). Hence the first two terms of (7) are $\frac12\sum_r(\lvert x_r(a^D)\rvert^2-\lvert x_r(\hat a)\rvert^2)+\mathrm{Err}$ over all rows within $40b$ of $D_i$. Put $w=a^D-\hat a$. An entry $\bar a_e$ reads frozen links, the position of $D$ and $U$ only within $10b$ of $e$ (`expansion.md` (4.1)). So $w_e=0$ for $d(e,D_i)>31b$, and all rows that read $w$ are in the sum. (Other clusters are farther than $60b$ from $D_i$.) With $\mathsf F,\mathsf j$ for all links active,

```math
\tfrac12\sum_r(\lvert x_r(a^D)\rvert^2-\lvert x_r(\hat a)\rvert^2)=\langle\mathsf F\hat a+\mathsf j,w\rangle+\tfrac12\langle w,\mathsf Fw\rangle\ge\tfrac1{2K_0}\lVert w\rVert^2-\mathrm{Err}, \tag{8}
```

because $\mathsf F\hat a+\mathsf j=(1-\mathsf F\mathsf C)\mathsf j=-\mathsf e\mathsf j$ is at most $C_Lte^{-c_Lb}$, $\lvert w\rvert\le C_Lt$, and $w$ has at most $C_L(1+b)^4m_i$ entries.

*Step 2: failed tests.* Let $\hat V=e^{\hat a}\bar V$. By `expansion.md` Lemma 4.3 (its proof uses (F), (L), (A) with $\mathsf K$) and `linear-flow.md` Theorem 2(c), in the axial gauge $U=e^{\mathsf b}$ near a test $q$,

```math
r_q(\hat V)\le C_jL^{-2}\sum_Pe^{-\kappa d(q,P)}r_P(U)+p\,t^2,\qquad r(U_qQ_q(\hat V)^{-1})\le\frac{C_j}\alpha\sum_Pe^{-\kappa d(q,P)}r_P(U)+p\,t^2, \tag{9}
```

$\kappa=\kappa_j/2$, for plaquettes and coarse links respectively. The second is $\alpha(\mathsf b-Q_r\mathsf A_0\mathsf b)=d_1'^\dagger\mathsf H'd_1'\mathsf b$. Good $P$ contribute at most $C_jt'$ to the sums. We choose $\mathsf W\ge\mathsf W(j)$ and $L\ge L(j)$ such that this part of the right sides, with $p\,t^2$, is at most $\frac14\delta t$, respectively $\frac14\mathsf Wt$. Let $q$ be a failed test, i.e. $r_q(V)\ge\delta t$ or $r(U_qQ_q(V)^{-1})\ge\mathsf Wt$.

(a) Suppose the quantity for $\hat V$ is at least one half of the threshold. Then the bad $P$ contribute at least a quarter of the threshold: $\sum_{P\,\rm bad}e^{-\kappa d(q,P)}r_P(U)\ge c_jt$. By Cauchy–Schwarz $\sum_{P\,\rm bad}e^{-\kappa d(q,P)}r_P(U)^2\ge c_jt^2$. Summing over all $q$ of this type, their number $m^{(a)}$ satisfies $c_jt^2m^{(a)}\le C_L\sum_{P\,\rm bad}r_P(U)^2$.

(b) Otherwise the quantity differs for $V$ and $\hat V$ by at least $\frac12\min(\delta,\mathsf W)t$. The links read by $q$ are within $\rho_0<20b$ of $q\in D_i$, so they are frozen and $V=e^{a^D}\bar V$ there. In the axial gauge both quantities are Lipschitz functions of the finitely many links, so $\sum_{e\text{ near }q}\lvert w_e\rvert^2\ge c_Lt^2$. Hence $m^{(b)}t^2\le C_L\lVert w\rVert^2$.

*Step 3: flags.* The number of flagged sites in $D_i$ is at most $4n_{\rm P}$, and $n_{\rm P}t'^2\le\sum_{\rm bad}r_P(U)^2$. By (S) the third term of (7) is at least $c_S\sum_{\rm bad}r_P(U)^2-\mathrm{Err}$. With (8), (a) and (b),

```math
\mathcal E_i\ge\tfrac1{2K_0}\lVert w\rVert^2+c_S\sum_{P\,\rm bad}r_P(U)^2-\mathrm{Err}\ge c_L^*t^2m_i-\mathrm{Err}. \tag{10}
```

The proof did not use that every seed of $D_i$ fails. If only $m^*$ of the tests and sites of $D_i$ are failed tests or flags for $(U,V)$, (10) holds with $m^*$ in place of $m_i$. In this case Err still contains $m_i$.

**Case II: some noises exceed $\mathsf W_1t$.** Let $\mathsf N\subset D_i$ be the set of these coarse links, $\mathsf n=\lvert\mathsf N\rvert$. As $V$ has small plaquettes, $Q_b(V)$ is the minimizing branch. Let $U'_b=Q_b(V)$ for $b\in\mathsf N$ and $U'_b=U_b$ otherwise. For $(U',V)$, with the same $D$ and the same frozen links, all noises are at most $\mathsf W_1t$, and Case I applies. We compare (6) for $U$ and $U'$.

* $\kappa_r^D$ is the same: rows with an active link, and the $\bar a_e$ on them, read $U$ only at distance $\ge8b$ from $D_i$.
* The frozen terms differ by $\sum_{b\in\mathsf N}\alpha\mathsf s(U_bQ_b(V)^{-1})\ge\frac\alpha2\mathsf W_1^2t^2\mathsf n$. The terms $S_X(V)$ are the same.
* $\Sigma_i(U)-\Sigma_i(U')$ is the difference of the masked actions. Only terms $S_X$ change which contain an end of a link of $\mathsf N$ or a site whose flag changes; these are at most $C\mathsf n$ sites. By the second bound in (4), used for $U$ and for $U'$, the difference is at most $C\,C_St^2\mathsf n$ plus Err.

The seeds counted for $(U,V)$ but not for $(U',V)$ are in $\mathsf N$ or are flags at its ends, at most $C\mathsf n$. So

```math
\mathcal E_i(U,V)\ge\mathcal E_i(U',V)+\bigl(\tfrac\alpha2\mathsf W_1^2-CC_S\bigr)t^2\mathsf n-\mathrm{Err}\ge c^*_Lt^2(m_i-C\mathsf n)+\bigl(\tfrac\alpha2\mathsf W_1^2-CC_S\bigr)t^2\mathsf n-\mathrm{Err}.
```

We may assume $c_L^*\le1$. Choose $\mathsf W_1$ with $\frac\alpha2\mathsf W_1^2\ge CC_S+C$. $C_S$ depends on $j,L$ only, so $\mathsf W_1$ and then $\mathsf K$ do too. $\square$

*Order of the constants.* $c_L^*$ depends on $\mathsf K$, which depends on $\mathsf W_1$. The choice of $\mathsf W_1$ needs only $c_L^*\le1$. So there is no circle.

**Proposition 4 (derivatives).** Assume (A). If $U$ has no flagged site within $100b$ of $D_i$, then the derivatives of $\mathcal E_i$ in $U$ up to order $R$, at fixed frozen links and tags, in directions of size $t$, are at most $C_L[(1+b)m_i]^C$. This holds also if $V$ has bad plaquettes in $D_i$.

*Proof.* There is no $\varrho$. $\kappa^D_r$, $\kappa^\emptyset_r$ are squares of $x_r(\bar a)$. By Theorem 1 and `expansion.md` Prop. 4.2(ii), $x_r$ and its derivatives are at most $C_L(1+b)^C$. (Frozen links read together with an active link satisfy $\lvert a_e\rvert\le C_1t$, since tests outside $D_i$ pass.) Frozen terms depend on $U$ only through $\alpha\mathsf s(U_bQ_b(V)^{-1})$, where $Q_b(V)$ is fixed; the derivatives are at most $C$. There are at most $C_L(1+b)^4m_i$ terms. $\square$

## 6. What is left for (E)

(E) is open for clusters in which some $r_p(V)>t$. By Proposition 3 the *statement* has to be changed first. I see two possibilities.

1. **Clipped price.** Replace the masked direct term in (5) by a function that does not vanish on bad plaquettes, for instance $\frac12c_{\rm d}\lvert k_p\rvert^2$ for $r_p\le t$ and $\frac12c_{\rm d}t\,r_p$ for $r_p>t$. (ch05 prices bad plaquettes in this way at the start.) Then $\mathcal T\ge c\,t^2$ per bad fine plaquette, and Proposition 3 does not apply. But the action of level $s$ has the same price, so for flagged coarse plaquettes $\frac12c_{\rm d}t'r_P(U)$ is now *subtracted*. One has to show: for all $U,V$ near $D_i$

   ```math
   \{\text{clipped fine price}\}+\{\text{noise}\}\ \ge\ \{\text{clipped coarse price}\}+c_Lt^2m_i-\mathrm{Err}
   ```

   (with the squared rows on the good part). For fields with many bad plaquettes this needs the gain $L^{-2}$ of averaging for the nonlinear map $Q_b$ in large fields, including the random branch of ch03. The direct estimate $r_P(U)\le\sum r_p(V)+\sum\text{noise}$ over the area of one representative loop gives a loss $C_jt\sum r_p$ against a gain $c_{\rm d}t\sum r_p$, with $C_j>c_{\rm d}$. I have no proof.

2. **Suppression in the correction terms.** Keep the mask, and require of the density of level $s+1$ that every connected set of flagged sites of $V$ is contained in the support of a factor of $\mathcal P(K)$ that is at most $e^{-c'S^2n}$, $n$ the number of its flagged sites. Then (E) is needed near bad fine plaquettes only in the form $\mathcal E_i\ge-\lbrace \text{part of }c'S^2/\beta\rbrace m_i$. The trivial bound above, $-p\,t^2m_i$, is not sufficient, since $p\,S^2$ is larger than $c'S^2$. One would need $-\varepsilon t^2m_i$ with small $\varepsilon$, and the constant $c'$ must not deteriorate with the level.

Either version also covers clusters that contain both types of seeds only after an additional argument at the boundary between the rough and the good part of the cluster.

## 7. Points that a referee should check first

1. (3): both $a(\pi_e)$ and $Q_ra$ change by the same root difference. This is what lets a *single* noise row control all links crossing from one cell to the next.
2. In (8), that $w$ has compact support, so that the sum over rows within $40b$ contains the complete square.
3. The use of (A$_{\mathsf K}$) twice in Step 1, for two different active sets with the same rows.
4. In Case II, that $\mathsf N$ lies in $D_i$ and that no $\kappa^D_r$ reads $U$ on $\mathsf N$.
5. Proposition 3, against the exact wording of (E): the field does not depend on $y$, and no term of $\mathcal T$ sees it.
