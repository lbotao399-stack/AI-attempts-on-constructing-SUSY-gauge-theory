# Energy near rough fields

**Status.** This file replaces hypothesis (E) of [expansion.md](expansion.md) by a theorem. Hypothesis (E) in its first form is false when the fine field has bad plaquettes ([fluctuation.md](fluctuation.md), Prop. 3), because the action is masked there. We give every bad plaquette a price that is *linear* in its curvature, and prove that the price of the coarse field is covered by the price and the action of the fine field.

Inputs: [linear-flow.md](linear-flow.md) Theorems 1, 2; [predictor.md](predictor.md) Lemma A1 and §A2; Lemma 4 of [loop.md](loop.md) (a statement on lattice chains); and one hypothesis on the classical action, (J′) in §1. (J′) is trivial at the first level. **It is not proved here for the lower levels.** The November 2026 manuscript was not used.

| statement | where |
|---|---|
| comparison of the block average with the straight transports, for every $V$ | Lemma 1 |
| linear interpolation as a chain identity, with powers of $L$ | Lemma 2 |
| nonabelian Stokes theorem with an error linear in the bad curvature | Lemma 3 |
| decomposition of the classical action of one step into local excess terms (gives (C)) | Prop. 4 |
| **energy bound with prices, for all $U$ and $V$** (replaces (E)) | Theorem 5 |
| what changes in the expansion | §6 |

## 1. Setting

Notation of `expansion.md`. $L=L_{s+1}$, $j=J_{s+1}\ge3$; $C_j,c_j,\kappa_j$ depend on $j,\alpha$ only, $C_L,c_L$ also on $L$. $t\le t'\le2t$. For $g\in\mathrm{SU}(2)$ let $r(g)=\lVert1-g\rVert\le2$ and $k(g)=\frac12(g-g^\dagger)$, so $\lvert k(g)\rvert=r(g)\sqrt{1-r(g)^2/4}\le r(g)$ and $\mathsf s(g)=\frac12r(g)^2\ge\frac12\lvert k(g)\rvert^2$. With quaternions $g=g_0+k(g)$, $1-g_0=\frac12r^2$, one sees

```math
\lvert k(gh)-k(g)-k(h)\rvert\le C\,r(g)r(h). \tag{1}
```

We use (1) in the following form. If $g=g_1\cdots g_n$ and $\sigma=\sum r(g_i)$, then $\lvert k(g)-\sum k(g_i)\rvert\le C\min(\sigma,\sigma^2)$. If $\sigma\le\sigma_1+\sigma_2$, then

```math
\min(\sigma,\sigma^2)\le 2\sigma_1+4\sigma_2^2 : \tag{2}
```

for $\sigma_1\ge\sigma_2$ use $\sigma\le2\sigma_1$, otherwise $\sigma^2\le4\sigma_2^2$. **(2) is the reason why the large curvature enters all errors linearly and the small one quadratically.**

**One step.** For a fine field $V$, a choice $\tau$ of the block map and a coarse field $U$ let $\eta_b=U_bQ_b(V,\tau)^{-1}$ be the noise. $h_y$ is the frame at $y$ on the cube $\mathsf D_y$ of side $n\le(2j+6)L$; $X_x(b)=h_{y,x}V(x\to x+L\hat\mu)h_{y+\hat\mu,x+L\hat\mu}^{-1}$; $M_b=\sum_x\mathsf w(x-Ly)X_x(b)$; $Q_b=M_b/\lvert M_b\rvert$ if $\lvert M_b\rvert>1-\epsilon_Q$, and otherwise $Q_b$ is one of the $X_x(b)$.

For a coarse site $y$ let $R_y$ be the sum of $r(V_p)$ over the plaquettes in the cubes $\mathsf D_{y'}$, $\lvert y'-y\rvert\le\rho$, and $R_y=R_y^{\rm g}+R_y^{\rm b}$ the parts of the good ($r\le t$) and bad plaquettes. $R_y^{\rm g}\le C_jL^4t$. Let $N_y$ be the maximum of $r(\eta_b)$ over the $b$ within distance $\rho$ of $y$. The radius $\rho=\rho(j)$ is so large that it contains all cells met by the squares $S_P(x)$, $\mathsf w(x-Ly)\ne0$, and by the transports from them to $y$. A plaquette or a link occurs in at most $C_j$ of the $R_y$, $N_y$.

**The action.** $\mathsf H$, $\mathsf H'$ are the metrics of levels $s+1$, $s$ (`linear-flow.md`, Theorem 1). Fix $c_{\rm d}=c_{\rm d}(j)\in(0,1]$ with $\mathsf H-c_{\rm d}$, $\mathsf H'-c_{\rm d}\ge c_{\rm d}$, and let $\ell=(\mathsf H-c_{\rm d})^{1/2}$. We write $\mathsf H$ in the form (5) of `fluctuation.md`: rows $c_{\rm d}^{1/2}k_p$, rows $(\ell^{R_0}k)_p$ of finite range $R_0$, and a rest $\epsilon$ with $\sum_{p''}\lvert\epsilon(p',p'')\rvert e^{cd(p',p'')}\le\varepsilon_0=C_je^{-cR_0}$.

**(J′)** At both levels $S_{\rm cl}=\sum_XS_X1[X\cap\mathrm{Bad}=\emptyset]$, where the $S_X$ are the terms of this quadratic form in the covariant curvatures $k_p$, and further gauge invariant local terms which, on all fields with $r_p\le\mathsf Kt$ in the support, satisfy, with derivatives up to order $R+2$ in directions of size $t$, $\sup_x\sum_{X\ni x}e^{(A+3)n(X)}\lvert S_X\rvert\le p\,(t^3+te^{-c_Lb})$. Here $\mathsf K=\mathsf K(j,L)$ is the constant of `fluctuation.md` §3.1, and the bound is that of the function $S_X$ without its indicator.

At level $N$, $S_{\rm cl,N}=\sum\frac12r_p^2$ and $r_p^2=\lvert k_p\rvert^2+\frac14r_p^4$, so (J′) holds with $\mathsf H=1$.

**Masks.** $\mathrm{Bad}$ is a set of sites. So the direct term of a plaquette is absent if one of its corners is a corner of a bad plaquette. We call a good plaquette *masked* in this case and *free* otherwise. A bad plaquette has at most $C$ masked neighbours.

**Prices.** For a field $W$ of the level with threshold $t$ put

```math
\Pi_t(W)=\tfrac14c_{\rm d}\,t\sum_{p\ \rm bad}r(W_p),\qquad \Pi=\Pi_t(V),\quad\Pi'=\Pi_{t'}(U). \tag{3}
```

*Change of the index.* If the index of the step differs from that of the preceding one, the input $S_{\rm cl,s+1}$ and its price were built with other constants $c_{\rm d}^{\rm in},R_0^{\rm in},\varepsilon_0^{\rm in}$. Step 3 below, which treats the fine field, is then carried out with these, and Step 4 with the constants of the new index. $L$ is chosen after the constants of both indices. We write one set of constants.

*Order of the constants.* $j,\alpha$; $R_0$; $\kappa'$; $K_1$; the noise threshold $\mathsf W$; $L$; then $y\ge y_0$. Each depends on the preceding ones only. In particular $K_1$, $\mathsf W$ do not depend on $L$.

**Transports.** For a fine site $x$ in the cell of $y''$ and a coarse site $y$ let $\mathfrak h_{y\leftarrow x}$ be $U(y\to y'')h_{y'',x}$, the transport along the straight coarse path in a fixed order of the axes, averaged over orders in $\mathrm{Ad}$. In expressions such as $\langle F_P,k_p\rangle$, with $F_P$ at $y$ and $k_p$ at $x$, this transport is understood.

## 2. The block average for arbitrary fields

**Lemma 1.** (a) For every $V$, $y$ and every choice in the definition

```math
\sum_{e\subset\mathsf D_y}r(h_{y,e^-}V_eh_{y,e^+}^{-1})\le C_jL\sum_{p\subset\mathsf D_y}r(V_p).
```

(b) For every $b$ at $y$ there is $g_b\in\mathrm{SU}(2)$ with $\sum_x\mathsf w(x-Ly)\lvert X_x(b)-g_b\rvert\le C_jL^{-2}R_y$.

(c) There is $\varepsilon_1=\varepsilon_1(j)>0$ such that, if $R_y\le\varepsilon_1L^2$, then $Q_b=M_b/\lvert M_b\rvert$ and $\xi_x=X_x(b)Q_b^{-1}$ satisfies

```math
\sum_x\mathsf w(x-Ly)k(\xi_x)=0,\qquad \sum_x\mathsf w(x-Ly)r(\xi_x)\le C_jL^{-2}R_y . \tag{4}
```

(d) For the four $x$-translates of a coarse plaquette $P$ at $y$, with $W_P(x)$ the holonomy of the straight square of side $L$ at $x$ transported by $h_{y,x}$,

```math
X_x(b_1)X_{x}(b_2)X_{x}(b_3)^{-1}X_{x}(b_4)^{-1}=W_P(x),
```

where $x$ stands for the point with the same position relative to the root of each link.

(e) $r(U_P)\le C_jL^{-2}R_y+CN_y$ if $R_y\le\varepsilon_1L^2$. In particular $r(U_P)\ge1$ implies $R_y^{\rm b}\ge c_jL^2$ or $N_y\ge c_j$. In all cases $r(U_P)\le C_L(R_y^{\rm b}+t+N_y)$.

*Proof.* (a) For a random axial frame this is the condition on the list in the definition. In the smooth branch $h$ is the minimizer. By (A.2) of `predictor.md` $h_x$ is the normalization of $m_x=\operatorname{av}_{x'',\sigma}h_{x''}V(\sigma_{x''x})$, $\lvert m_x\rvert\ge0.88$, where the average is over $x''\in\mathsf D_y$ and the orders. For a link $e=(x,x')$

```math
\lvert m_xV_e-m_{x'}\rvert\le\operatorname*{av}_{x'',\sigma}r\bigl(V(\sigma_{x''x})V_eV(\sigma_{x''x'})^{-1}\bigr).
```

The right side is at most the average over $x''$ of the sum of $r(V_p)$ over the strips between the two paths. By the count in Lemma A1 of `predictor.md` the sum over $e$ is at most $n\sum_pr(V_p)$ for each order. Normalization of two vectors of length at least $0.88$ costs a factor at most $3$.

(b) Let $b=(y,y+\hat\mu)$, $y'=y+\hat\mu$, and $G_x=h_{y,x}h_{y',x}^{-1}$ on the box $\mathsf D_y\cap\mathsf D_{y'}$. It has sides between $4L$ and $n$ and contains all $x$, $x+L\hat\mu$ with $\mathsf w(x-Ly)\ne0$. For a link of the box $\lvert G_x-G_{x'}\rvert\le r(h_yV_eh_y^{-1})+r(h_{y'}V_eh_{y'}^{-1})$. Join two points $x,x_0$ of the box by the axial path. A link lies on the paths of at most $n^5$ pairs. So the mean over $x_0$ of $\sum_x\lvert G_x-G_{x_0}\rvert$ is at most $C_jL\sum_e\lvert G_{e^-}-G_{e^+}\rvert\le C_jL^2R_y$ by (a). Take $g_b=G_{x_0}$ for a point $x_0$ for which the sum is at most this mean. Further

```math
\lvert X_x-g_b\rvert\le\sum_{e\subset(x\to x+L\hat\mu)}r(h_yV_eh_y^{-1})+\lvert G_{x+L\hat\mu}-g_b\rvert .
```

Multiply by $\mathsf w\le C_jL^{-4}$ and sum over $x$. A link lies on $L$ of the lines. With (a) the first term gives $C_jL^{-4}\cdot L\cdot LR_y$, the second $C_jL^{-4}\cdot L^2R_y$.

(c) $\lvert M_b-g_b\rvert\le C_jL^{-2}R_y\le C_j\varepsilon_1$. So $\lvert M_b\rvert>1-\epsilon_Q$ for small $\varepsilon_1$, $\lvert Q_b-g_b\rvert\le2\lvert M_b-g_b\rvert$, and the second claim follows from (b), as $r(\xi_x)=\lvert X_x-Q_b\rvert$. The first: $\sum\mathsf w\,\xi_x=M_bQ_b^{-1}=\lvert M_b\rvert$ is real.

(d) The frames at the four corners cancel, because the two links that meet at a coarse corner use the same frame and the same relative position. (e) By (d) $U_P$ is obtained from $W_P(x)$ by inserting conjugates of the $\eta_b$ and $\xi_x(b)^{-1}$. So $r(U_P)\le r(W_P(x))+\sum_{i\le4}(r(\xi_x(b_i))+r(\eta_{b_i}))$ for every $x$. Average with $\mathsf w$. $W_P(x)$ is a product of conjugates of the $V_p^{\pm1}$, $p$ in the square $S_P(x)$. A given $p$ lies in $S_P(x)$ for at most $L^2$ points $x$, so

```math
\sum_x\mathsf w(x-Ly)\sum_{p\subset S_P(x)}r(V_p)\le C_jL^{-2}R_y . \tag{5}
```

The last statements follow since $R_y^{\rm g}\le C_jL^4t$ and $r\le2$. $\square$

This lemma is where the definition of the block map for rough fields matters. The frame is chosen from the list of axial frames with a good sum. For a frame with a fixed starting point a single bad plaquette near the root could change a positive fraction of the $X_x$, and the factor $L^{-2}$ would be lost.

**Consequence (transports).** Let $\vartheta_y=C_L(R_y^{\rm b}+t+N_y)$. Two transports from a fine site in the cell of $y''$ to the site $y$, each composed of frames $h$, fine paths inside the cubes used above, and coarse links, differ by at most $\sum\vartheta_{y'''}$, summed over the coarse sites near the paths and the coarse plaquettes between them. Indeed every single $r(h_yV_eh_y^{-1})$ is at most $C_L(R_y^{\rm b}+t)$ by (a), every $\lvert G_x-g_b\rvert$ is bounded in the same way, $\lvert U_b-g_b\rvert\le N_y+\lvert Q_b-g_b\rvert$, and if $R_y>\varepsilon_1L^2$ the claim is trivial for large $C_L$.

## 3. The linear interpolation as a chain identity

On $\mathbb Z^4$ or a torus let $\Psi=\Psi_{\rm g}$ be the kernel of Theorem 2(c) of `linear-flow.md`, applied to arbitrary coarse plaquette functions, and

```math
(Q_2F)_P=\sum_x\mathsf w(x-Ly)\sum_{p\subset S_P(x)}F_p .
```

Then $Q_2d_1=d_1'Q_1$, and $\lvert Q_2(P,p)\rvert\le C_jL^{-2}$.

**Lemma 2.** There are kernels $\mathsf Y$ (from coarse plaquettes to fine 3-cells) and $\mathsf X$ (from coarse 3-cells to fine plaquettes), invariant under the lattice symmetries, with

```math
\mathsf H\Psi=Q_2^\dagger\mathsf H'+d_2^\dagger\mathsf Y+\mathsf Xd_2',\qquad \lvert\mathsf Y(c,P)\rvert\le C_jL^{-1}e^{-c_jd(c,P)},\quad\lvert\mathsf X(p,c')\rvert\le C_jL^{-2}e^{-c_jd(p,c')}, \tag{6}
```

distances in coarse units, and there are decaying coarse kernels $\mathsf x,\mathsf y$, bounded by $C_j$, with

```math
\Psi^\dagger\mathsf H\Psi+\alpha^{-1}\mathsf H'd_1'd_1'^\dagger\mathsf H'=\mathsf H'+\mathsf xd_2'+d_2'^\dagger\mathsf y . \tag{7}
```

*Proof.* *On closed functions.* Let $B=d_1'\mathsf b$, $a=\mathsf A_1\mathsf b$, $\zeta=d_1'^\dagger\mathsf H'B$. By Prop. 1 of `linear-flow.md` $\mathsf b-Q_1a=\alpha^{-1}\zeta$ and $d_1^\dagger\mathsf Hd_1a=Q_1^\dagger\zeta$. The second equation says $d_1^\dagger(\mathsf H\Psi-Q_2^\dagger\mathsf H')B=0$. The value of the minimum is $\frac12\langle d_1a,\mathsf Hd_1a\rangle+\frac1{2\alpha}\lvert\zeta\rvert^2=\frac12\langle B,\mathsf H'B\rangle$. So the form belonging to $\Psi^\dagger\mathsf H\Psi+\alpha^{-1}\mathsf H'd_1'd_1'^\dagger\mathsf H'-\mathsf H'$ vanishes on the range of $d_1'$, and (7) is Lemma 4 of `loop.md`.

*Contractions.* Let $h_o$ be the contraction of $\mathbb Z^4$ to the site $o$ along the axes, averaged over their orders, acting on chains: $\partial h_o+h_o\partial=1$ in positive degree, $\partial h_oz=z-(\sum z)o$ in degree zero, with $\partial=d^\dagger$. Let $\bar h_y$ be the average of $h_o$ over $o$ in the cell of $y$. *If $\lvert z(\cdot)\rvert\le z_0e^{-c\lvert\cdot/L-y\rvert}$ on fine cells, then $\lvert\bar h_yz\rvert\le C(c)Lz_0e^{-\frac c2\lvert\cdot/L-y\rvert}$.* To see this fix a cell $c'$ in the image and an order of the axes. If $c'$ is produced in stage $i$, the coordinates $1,\dots,i-1$ of $c'$ are those of $o$, which has probability at most $L^{-(i-1)}$. The coordinates $i+1,\dots,4$ are those of the original cell, and the coordinate $i$ of $c'$ lies between those of $o$ and of the original cell. The sum over the free coordinates of the original cell gives $C L^{i-1}\cdot L$ with the exponential.

*Coarse contraction with smooth coefficients.* If $\mathsf D(e,\cdot)$ is, for each fine cell $e$, a coarse chain with $\partial'\mathsf D(e,\cdot)=0$, put $\mathsf X_0(e,\cdot)=\sum_y\varpi_y(e)h'_y\mathsf D(e,\cdot)$ with a partition of unity $\varpi_y$ on the scale $L$, whose first differences are at most $CL^{-1}$ and which is invariant under the symmetries. Then $\mathsf D=\mathsf X_0d'$, and $\mathsf X_0$ and its first fine differences satisfy the same bounds as $\mathsf D$ and its first differences, up to $C_j$.

*Proof of (6).* Let $\mathsf J=\mathsf H\Psi-Q_2^\dagger\mathsf H'$ and $\mathsf D=d_1^\dagger\mathsf J$. By Theorem 2(c) and because $\mathsf w$ has index $j\ge3$, $\lvert\mathsf J\rvert\le C_jL^{-2}$, $\lvert\mathsf D\rvert\le C_jL^{-3}$ and $\lvert\nabla\mathsf D\rvert\le C_jL^{-4}$, all with exponential decay. (For $Q_2^\dagger\mathsf H'$ note $d_1^\dagger Q_2^\dagger\mathsf H'=Q_1^\dagger d_1'^\dagger\mathsf H'$, and $\lvert Q_1(b,e)\rvert\le C_jL^{-3}$.) $\mathsf D$ vanishes on the range of $d_1'$, so $\mathsf D=\mathsf X_0d_2'$ with $\lvert\mathsf X_0\rvert\le C_jL^{-3}$, $\lvert\nabla\mathsf X_0\rvert\le C_jL^{-4}$.

Next we make the columns of $\mathsf X_0$ closed. $\partial\mathsf X_0d_2'=\partial\mathsf D=0$, so $\partial\mathsf X_0=\mathsf Zd_3'$ with $\lvert\mathsf Z\rvert\le C_jL^{-4}$. The sum $\sum_x\mathsf Z(x,c_4)$ does not depend on the 4-cell $c_4$. A reflection changes the orientation of $c_4$, so it is zero. Hence $\mathsf Z=\partial\mathsf V$ with $\mathsf V(\cdot,c_4)=\bar h\mathsf Z(\cdot,c_4)$, $\lvert\mathsf V\rvert\le C_jL^{-3}$. Replace $\mathsf X_0$ by $\mathsf X_0-\mathsf Vd_3'$. This does not change $\mathsf X_0d_2'$, and now $\partial\mathsf X_0=0$.

For the column $P$ of $\mathsf J$, with $\bar h_P$ the contraction to the cell of $P$: $\mathsf J(\cdot,P)=\partial\bar h_P\mathsf J(\cdot,P)+\bar h_P\mathsf D(\cdot,P)$. The first term is of the form $d_2^\dagger\mathsf Y$ with the bound $L\cdot L^{-2}$. In the second insert $\mathsf D(\cdot,P)=\sum_{c'}\mathsf X_0(\cdot,c')d_2'(c',P)$ and write $\bar h_P=\bar h_{c'}+(\bar h_P-\bar h_{c'})$. The part with $\bar h_{c'}$ is $\mathsf Xd_2'$ with $\mathsf X(\cdot,c')=\bar h_{c'}\mathsf X_0(\cdot,c')$, bounded by $L\cdot L^{-3}$. The chain $z=(\bar h_P-\bar h_{c'})\mathsf X_0(\cdot,c')$ satisfies $\partial z=\mathsf X_0-\mathsf X_0=0$, because $\partial\mathsf X_0=0$. So $z=\partial\bar h_{c'}z$, which is again of the form $d_2^\dagger\mathsf Y$, with the bound $L\cdot L\cdot L^{-3}=L^{-1}$. On a torus periodize the kernels. $\square$

## 4. The local decomposition

Let $B$ be a function on coarse plaquettes with values in the adjoint space at the base point. Put, with the transports of §1,

```math
\hat F=\Psi B,\qquad\zeta=d_1'^\dagger\mathsf H'B,\qquad\kappa_b=k(\eta_b),\qquad k=k(V_\cdot),\quad k'=k(U_\cdot).
```

**Lemma 3 (Stokes).** Let $\mathsf{st}_P=(Q_2k)_P+(d_1'\kappa)_P-k'_P$, all terms transported to the base point $y$ of $P$. For all $U,V$

```math
\lvert\mathsf{st}_P\rvert\le C_jL^{-2}R_y^{\rm b}+C_L(t^2+N_y^2). \tag{8}
```

For a fine 3-cell $c$ in the cell of $y''$, transported to $y$,

```math
\lvert(d_2k)_c\rvert\le C\sum_{p\subset c,\ \rm bad}r(V_p)+C_L\,t\sum\vartheta+Ct^2,\qquad \lvert(d_2'k')_{c'}\rvert\le C\Bigl(\sum_{P\subset c'}r(U_P)\Bigr)^2, \tag{9}
```

the sum of $\vartheta$ over the coarse sites near the path from $y''$ to $y$.

*Proof.* *Case 1: $R_y>\varepsilon_1L^2$ or $N_y>\varepsilon_2$*, $\varepsilon_2$ an absolute constant. By (5) $\lvert\mathsf{st}_P\rvert\le C_jL^{-2}R_y+5$. In the first subcase $R_y^{\rm b}\ge\frac12\varepsilon_1L^2$, so $R_y\le2R_y^{\rm b}$ and $5\le C_jL^{-2}R_y^{\rm b}$. In the second $5\le CN_y^2$, and $L^{-2}R^{\rm g}_y\le C_L$.

*Case 2.* (i) $W_P(x)$ is a product of conjugates of $V_p^{\pm1}$, $p\subset S_P(x)$. By (1), (2) with $\sigma_1$ the sum over the bad $p$ and $\sigma_2\le L^2t$, $k(W_P(x))$ equals the sum of the transported $k_p$ up to $C\sum_{\rm bad}r_p+CL^4t^2$. Average over $x$ with (5). Replacing the transports by those of §1 changes a bad term by at most $2r_p$ and a good one by at most $t\sum\vartheta\le C_Lt(R_y^{\rm b}+t+N_y)$. So $\sum_x\mathsf w\,k(W_P(x))=(Q_2k)_P$ up to the right side of (8), as $C_Lt\,R_y^{\rm b}\le L^{-2}R_y^{\rm b}$ for large $y$.

(ii) By Lemma 1(d) $X_x(b)=\xi_x(b)\eta_b^{-1}U_b$. So $k(W_P(x))=k'_P+\sum_i\pm(k(\xi_x(b_i))-\kappa_{b_i})$, transported, up to $C\min(\sigma_x,\sigma_x^2)$ for products of the $\xi,\eta$ with each other, and up to $C\,r(U_P)\sum_i(r(\xi_x(b_i))+r(\eta_{b_i}))$ for the change of the transports. Here $\sigma_x=\sum_i(r(\xi_x(b_i))+r(\eta_{b_i}))$. The terms linear in $k(\xi_x)$ vanish after the average, by (4). It remains to bound the averages of the errors.

If $R_y^{\rm b}\ge C_L^0(t+N_y)$ with a large $C_L^0$, then $R_y\le2R_y^{\rm b}$, $N_y\le L^{-2}R_y^{\rm b}$, and by (4) the average of $\sigma_x$, hence of all errors, is at most $C_jL^{-2}R_y^{\rm b}$. Otherwise $R_y\le C_L(t+N_y)$. Then every single $r(\xi_x(b))$ is at most $C_L(t+N_y)$ (the bounds in the proof of Lemma 1(b) hold for each $x$ with a constant $C_L$), and so is $r(U_P)$, and the errors are at most $C_L(t^2+N_y^2)$.

(iii) The Bianchi identity: an ordered product of conjugates of the six $V_p^{\pm1}$ of a cube is $1$. Use (1), (2) with $\sigma_2\le6t$, and change the transports as before. For $k'$ the same with $\sigma^2$ only. $\square$

**Proposition 4.** For every $U,V,\tau$ and every $B$

```math
\begin{aligned}
\tfrac12\langle k,\mathsf Hk\rangle+\tfrac\alpha2\lvert\kappa\rvert^2={}&\tfrac12\langle k-\hat F,\mathsf H(k-\hat F)\rangle+\tfrac\alpha2\lvert\kappa-\alpha^{-1}\zeta\rvert^2+\langle\mathsf H'B,k'\rangle-\tfrac12\langle B,\mathsf H'B\rangle\\
&+\langle\mathsf YB,d_2k\rangle+\langle\mathsf Xd_2'B,k\rangle+\langle\mathsf H'B,\mathsf{st}\rangle-\tfrac12\langle B,(\mathsf xd_2'+d_2'^\dagger\mathsf y)B\rangle+\mathfrak t(B),
\end{aligned} \tag{10}
```

where $\mathfrak t(B)$ collects the changes of transports. Each term is a sum over coarse sites $y$ of functions of the fields near $y$, with exponentially decaying dependence.

*Proof.* Complete the squares. The terms linear in $\hat F$ and $\zeta$ are $\langle\mathsf H\Psi B,k\rangle+\langle\zeta,\kappa\rangle$. Insert (6) and the definition of $\mathsf{st}$: $\langle\mathsf H'B,Q_2k\rangle+\langle\mathsf H'B,d_1'\kappa\rangle=\langle\mathsf H'B,k'+\mathsf{st}\rangle$. The quadratic terms are $-\frac12\langle B,(\Psi^\dagger\mathsf H\Psi+\alpha^{-1}\mathsf H'd_1'd_1'^\dagger\mathsf H')B\rangle$; insert (7). All these are identities between products of kernels. In the flat case they hold term by term. With transports each product of kernels along a pair of paths differs from the product along the direct path by $\lvert\mathrm{Ad}(g)-1\rvert$, $g$ the holonomy of the closed path. This defines $\mathfrak t(B)$. $\square$

*Hypothesis (C).* Take $B=k'$ and small fields, $V$ the stationary field of $U$. Then $\hat F=k$ and $\alpha^{-1}\zeta=\kappa$ up to second order, $\langle\mathsf H'B,k'\rangle-\frac12\langle B,\mathsf H'B\rangle=\frac12\langle k',\mathsf H'k'\rangle$ is the quadratic part of $S_{\rm cl,s}(U)$, and all terms in the second line of (10) contain $d_2k$, $d_2'k'$, $\mathsf{st}$ or a change of transports. They are at most $C_L(1+b)^Ct^3$ per site and local. So (C) holds with these terms as $c_X$, together with the higher terms in (J′).

## 5. The energy bound

For a set $D_i$ as in `expansion.md` §6.3 let $V^\sharp$ be $V$ on the frozen links and $e^{\bar a^D}\bar V(U)$ on the active ones. *Masks and prices of the fine field are always those of the set $\mathrm{Bad}_D(V)$ of corners of bad plaquettes in $D$.* They depend on frozen links only. Every plaquette of $V^\sharp$ which contains an active link is therefore free. It satisfies $r\le\mathsf Kt$, which may be larger than $t$; in the estimates below this changes only constants $C_L$. Plaquettes within distance $2R_0+2$ of a bad one consist of frozen links, and the good ones among them have $r\le t$.

*Local terms.* In (10) we cut all kernels at distance $b/8$ and assign each remaining pair of points to a base point $y$. The part cut off is a sum of terms $\mathfrak c_X$, defined for all fields, with

```math
\sup_x\sum_{X\ni x}e^{(A+3)n(X)}\lvert\mathfrak c_X\rvert\le C_Le^{-c_Lb}, \tag{11a}
```

because $\lvert k\rvert\le1$ and the kernels decay exponentially. The $\beta\,\mathfrak c_X$ are small by (0.2) of `expansion.md`, also on rough fields. They enter the list §6.4 there as item 3. If their support contains flagged sites, it meets the corresponding seeds. Let $e_y(U,V;B)$ be the part with base point $y$ of the cut form of

```math
\mathcal T(U,V)-S_{\rm cl,s}(U),
```

written with (10). Its sum over $y$ is the same function for all $B$, up to the terms (11a). The terms of third and higher order that belong to a base point $y$ with $d(y,D)>40b$ are the $c_X$ and, at $Z=0$, the $T_X$. We *define*

```math
\mathcal E_i=\sum_{y:\ d(y,D_i)\le40b}e_y(U,V^\sharp;k')-\{\text{the }c_X(U),\,T_X(\bar a,U,V)\text{ based there which (6.7) lists separately}\},\qquad\mathcal E_i^\Pi=\mathcal E_i+\Pi(V;D_i)-\Pi'(U;D_i), \tag{11}
```

with the prices of the bad plaquettes near $D_i$. $\mathcal E_i$ reads $U$ and $V$ only within distance $41b$ of $D_i$, as is needed for the multiplicativity of the weights (`expansion.md`, Lemma 6.1). The subtracted terms are at most $p\,(t^3+te^{-c_Lb})m_i$. If $V$ has no bad plaquette and $r_P(U)\le\mathsf Kt$ near $D_i$, (11) is the $\mathcal E_i$ of `fluctuation.md` up to the same error. (6.7) of `expansion.md` holds with this definition: for $d(y,D)>31b$ the $e_y$ at $Z=0$ consist of terms of third order and of terms (11a).

**Theorem 5.** Assume (J′). Let $\mathsf W\ge\mathsf W(j)$, $L\ge L(j)$, $y\ge y_0$. For all $U$, $V$, all choices of the block map and every cluster $D_i$ with $m_i$ seeds,

```math
\mathcal E_i^\Pi\ \ge\ c_jt^2m_i+\tfrac1{10}\Pi(V;D_i)-p\,(t^3+te^{-c_Lb})\,m_i. \tag{12}
```

There is no condition on the size of the fields.

*Proof.* By (11a) the parts of the kernels beyond the distance $b/8$ contribute at most $C_L(1+b)^4e^{-c_Lb}m_i$ to the sums over the window. This is contained in the error of (12), after a change of $c_L$, since $e^{-c_Lb/2}\le t$ by (0.2) of `expansion.md`. Below, *tails* are such terms.

**Step 1: the test function.** For a coarse plaquette $P$ put

```math
\varphi_P=\min\Bigl\{1,\ \min_{P'}e^{\kappa'd(P,P')}\frac{K_1t'}{r(U_{P'})}\Bigr\},\qquad B=\varphi k', \tag{13}
```

$P'$ running over the bad plaquettes of $U$ near $D_i$. Then $\lvert B_P\rvert\le\varphi_Pr(U_P)\le K_1t'$ and $\varphi_P\le e^{\kappa'd(P,P')}\varphi_{P'}$. $\varphi_P<1$ only within distance $C\kappa'^{-1}\log(1/t)\le b/8$ of a bad plaquette. The sums of $e_y(\cdot;k')$ and $e_y(\cdot;\varphi k')$ over all $y$ of the torus are equal, by (10), and the summands agree for $d(y,D_i)>b$ up to tails. So

```math
\mathcal E_i=\sum_{d(y,D_i)\le40b}e_y(U,V^\sharp;\varphi k')+\text{tails}.
```

*This is the only place where the localization is used: a change of the test function near $D_i$ does not change the sum.* We write $V$ for $V^\sharp$, and all sums are over the window of radius $40b$. $\mathrm{Err}$ denotes $p\,(t^3+te^{-c_Lb})m_i$. By `linear-flow.md`, Theorem 2(c),

```math
\lvert\hat F_p\rvert\le C_jL^{-2}K_1t\le\tfrac1{32}t,\qquad \lvert\zeta_b\rvert\le C_jK_1t . \tag{14}
```

**Step 2: errors.** We claim: the second line of (10) is at least

```math
-C_jK_1L^{-1}t\sum_{p\ \rm bad}r(V_p)-\tfrac{c_{\rm d}}{16}\sum_{p\ \rm free}\lvert k_p-\hat F_p\rvert^2-C_Lt\sum_br(\eta_b)^2-C_j\sum_{c'}\lvert(d_2'B)_{c'}\rvert\,\lvert B\rvert_{c'}-\mathrm{Err}, \tag{15}
```

where $\lvert B\rvert_{c'}=\sum_Pe^{-c_jd(P,c')}\lvert B_P\rvert$.

* $\langle\mathsf YB,d_2k\rangle$: $\lvert\mathsf YB\rvert\le C_jL^{-1}K_1t$ by (6). With (9) the bad plaquettes give the first term of (15). The rest is $C_Lt\,(t\vartheta+t^2)$, and $t^2\vartheta\le C_L(t^2R^{\rm b}+t^3+t^2N)$. Here $C_Lt^2R^{\rm b}$ is contained in the first term for large $y$, and $t^2N\le t^3+tN^2$.
* $\langle\mathsf H'B,\mathsf{st}\rangle$: $\lvert\mathsf H'B\rvert\le C_jK_1t$ and (8).
* $\langle\mathsf Xd_2'B,k\rangle$. Bad $p$: $\lvert\mathsf Xd_2'B\rvert\le C_jL^{-2}K_1t$. Good $p$: $k=\hat F+(k-\hat F)$. As $\lvert\hat F\rvert\le C_jL^{-2}\sum e^{-\kappa_jd}\lvert B\rvert$ and there are $L^4$ sites in a cell, the first part is at most $C_j\sum\lvert d_2'B\rvert\,\lvert B\rvert_{c'}$. For the second use $uv\le\frac{c_{\rm d}}{16}v^2+Cu^2$ and $\sum_p\lvert\mathsf Xd_2'B\rvert^2\le C_jL^4L^{-4}\sum\lvert d_2'B\rvert^2$, and $\lvert d_2'B\rvert\le C_j\lvert B\rvert_{c'}$. If $p$ is masked, there is no direct term for this. Then $\lvert k-\hat F\rvert\le2t$, the product is at most $C_jL^{-2}K_1t^2$, and we charge it to a bad plaquette with a common corner, where it is contained in the first term of (15).
* The term with $\mathsf x,\mathsf y$ is contained in the fourth term.
* Transports: a change of a transport multiplies a product of two curvatures, or of $\zeta$ with $\kappa$. If one factor is a bad $k_p$ of the fine field, the coefficient is at most $C_jL^{-2}K_1t$. If all fine factors are good, the change is at most $C_Lt^2\vartheta$. For products of $\kappa$ with $\zeta$ it is $C_LtN\vartheta\le C_Lt(N^2+(R^{\rm b}+t)N)$. For $C_LtNR^{\rm b}$: if $N\le L^{-3}/C_L$ it is contained in the first term of (15), otherwise bound the change of the transport by $2$ and obtain $C_jK_1tN\le C_LtN^2$. Products of two $B$ at distance $d$ occur with the change $\sum r(U_{P''})$ over the plaquettes between the paths; they are treated like $d_2'B$ in Step 4.

**Step 3: the fine field.** The action on the left of (10) is masked. We compare term by term.

*Direct terms.* For free $p$, $\frac12c_{\rm d}\lvert k_p\rvert^2=c_{\rm d}\langle\hat F_p,k_p\rangle-\frac12c_{\rm d}\lvert\hat F_p\rvert^2+\frac12c_{\rm d}\lvert k_p-\hat F_p\rvert^2$. For bad $p$ there is no direct term, but the price. By (14)

```math
\tfrac14c_{\rm d}t\,r(V_p)\ \ge\ c_{\rm d}\langle\hat F_p,k_p\rangle-\tfrac12c_{\rm d}\lvert\hat F_p\rvert^2+\tfrac18c_{\rm d}t\,r(V_p). \tag{16}
```

For a masked $p$ the right side of the identity for free $p$, without its square, is missing. It is at most $C_jL^{-2}K_1t^2$. Charged to a neighbouring bad plaquette this is again a term $C_jL^{-2}K_1t\,r(V_{p'})$.

**(16) holds for every size of $r(V_p)$.** This is the point of the linear price: the tangent of the parabola at the small value $\hat F_p$ lies below it.

*Rows $\ell^{R_0}$.* An unmasked row is $\frac12\lvert\ell^{R_0}k\rvert^2\ge\langle\ell^{R_0}\hat F,\ell^{R_0}k\rangle-\frac12\lvert\ell^{R_0}\hat F\rvert^2$. For a masked row the right side is missing. It is at most $C_jL^{-2}K_1t\sum\lvert k_{p'}\rvert$, $p'$ within $2R_0+2$ of a bad plaquette. The good $p'$ have $\lvert k_{p'}\rvert\le t$, and $t$ is at most the $r(V_p)$ of the bad plaquette. So the total loss is at most $C_jL^{-2}K_1t\sum_{\rm bad}r(V_p)$.

*Terms $\epsilon$.* Unmasked supports contain free plaquettes only. Completing the square leaves $\epsilon(k-\hat F,k-\hat F)\ge-\varepsilon_0\sum_{\rm free}\lvert k-\hat F\rvert^2$. Masked ones are treated like masked rows: if a bad $p$ is within distance $d(p',p'')+1$, then the sum over $p',p''$ of $\lvert\epsilon(p',p'')\rvert$ converges, uniformly in $p$.

*Noise.* $\alpha\mathsf s(\eta_b)\ge\frac\alpha2\lvert\kappa_b\rvert^2$. If $r(\eta_b)\ge\mathsf Wt$, then $\alpha\mathsf s(\eta_b)-\langle\zeta_b,\kappa_b\rangle\ge\frac\alpha2r^2-C_jK_1t\,r\ge\frac\alpha4r(\eta_b)^2$ for $\mathsf W\ge\mathsf W(j)$. Otherwise $tr(\eta_b)^2\leq\mathsf W^2t^3$ is contained in $\mathrm{Err}$.

*Higher terms* of (J′) are in $\mathrm{Err}$. For $R_0\ge R_0(j)$ and $L\ge L(j)$ we obtain from Steps 2 and 3

```math
\begin{aligned}
\mathcal T(U,V)+\Pi(V)\ \ge{}&\tfrac{c_{\rm d}}4\sum_{\rm free}\lvert k_p-\hat F_p\rvert^2+\tfrac{c_{\rm d}}{10}t\sum_{\rm bad}r(V_p)+\tfrac\alpha5\sum_{b:\,r(\eta_b)\ge\mathsf Wt}r(\eta_b)^2\\
&+\langle\mathsf H'B,k'\rangle-\tfrac12\langle B,\mathsf H'B\rangle-C_j\sum_{c'}\lvert d_2'B\rvert\,\lvert B\rvert_{c'}-\mathrm{Err}.
\end{aligned} \tag{17}
```

**Step 4: the coarse field.** We claim that the second line of (17), together with one half of the second and third term of the first line, is at least

```math
S_{\rm cl,s}(U)+\Pi'(U)+c_jt'^2\,\#\{\text{bad }P\}-\mathrm{Err}. \tag{18}
```

*Very large plaquettes.* If $r(U_P)\ge\varepsilon_3$, $\varepsilon_3=\varepsilon_3(j)$ small, then by Lemma 1(e) $R_y^{\rm b}\ge c_j\varepsilon_3L^2$ or $N_y\ge c_j\varepsilon_3$. In the first case $\frac1{20}c_{\rm d}t\sum r(V_p)$ near $y$ is at least $c_j'L^2t$, in the second case $\frac\alpha{10}r(\eta_b)^2\ge c_j''$. So for $L\ge L(j)$ and $y\ge y_0$ *each such plaquette is paid with an amount $\Lambda t$, where $\Lambda=\Lambda(j)$ is as large as we need*. (A bad fine plaquette pays for at most $C_j$ coarse ones.)

*Closedness.* $(d_2'B)_{c'}=\varphi_{P}(d_2'k')_{c'}+\sum(\varphi_{P''}-\varphi_P)k'_{P''}$, transported. So $\lvert d_2'B\rvert\le C\kappa'\sum_{P\subset c'}\varphi_P\lvert k'_P\rvert1[\varphi<1\text{ near }c']+C\varphi(\sum_{P\subset c'}r(U_P))^2$. With $\varphi_P\le e^{\kappa'd}\varphi_{P'}$ and $\kappa'\le\frac14c_j$ the first part contributes at most $C_j\kappa'\sum_{\varphi_P<1\ \rm near}\varphi_P^2\lvert k_P'\rvert^2$ to $\sum\lvert d_2'B\rvert\lvert B\rvert_{c'}$. The second part, and the change of transports in products of two $B$: if all plaquettes that occur have $r(U)\le\varepsilon_3$, it is at most $C_j\varepsilon_3\sum\varphi_P^2r(U_P)^2$ over bad $P$, plus $C_j\varepsilon_3t'^2$ per bad $P$ for good plaquettes next to it, plus $C_jt'^3$ per site. The second of these is covered by the last term of (18) for small $\varepsilon_3$. If one has $r(U)>\varepsilon_3$, then the term is at most $C_jK_1^2t^2$ times a decaying factor. This is paid by the amount $\Lambda t$, for large $y$.

*The quadratic form.* Write $\mathsf H'=c_{\rm d}+\ell'^{R_0\dagger}\ell'^{R_0}+\epsilon$. For the direct term $\langle c_{\rm d}B,k'\rangle-\frac12c_{\rm d}\lvert B\rvert^2=c_{\rm d}(\varphi_P-\frac12\varphi_P^2)\lvert k'_P\rvert^2\ge\frac12c_{\rm d}\varphi_P\lvert k_P'\rvert^2$. For a row with base point $P$, $\ell'B=\varphi_P\ell'k'+\mathsf e$, $\lvert\mathsf e\rvert\le C_j\kappa'\varphi_P\sum_{P''}e^{-c_jd}\lvert k'_{P''}\rvert$, and

```math
\langle\ell'B,\ell'k'\rangle-\tfrac12\lvert\ell'B\rvert^2=(\varphi_P-\tfrac12\varphi_P^2)\lvert\ell'k'\rvert^2+(1-\varphi_P)\langle\mathsf e,\ell'k'\rangle-\tfrac12\lvert\mathsf e\rvert^2 ,
```

so the last two terms are at least $-C_j\kappa'\varphi_P\sum_{P''}e^{-c_jd}\lvert k'_{P''}\rvert^2$, and they vanish if $\varphi=1$ within the range of the row. The $\epsilon$ terms are treated in the same way: at $\varphi=1$ they are those of $S_{\rm cl,s}$, and masked ones cost at most $C_j\varepsilon_0\sum_{\rm bad}\varphi_Pr(U_P)^2+C_j\varepsilon_0t'^2\#\{\text{bad}\}$. Rows that are masked in $S_{\rm cl,s}$ are positive here and may be dropped.

*Plaquettes with $\varphi_P=1$.* Free ones contribute exactly their terms in $S_{\rm cl,s}$. Masked ones have no term there and a positive one here. For bad ones with $r=r(U_P)\le K_1t'$ (small) the direct term is $\frac12c_{\rm d}r^2(1-\frac14r^2)$, the price is $\frac14c_{\rm d}t'r\le\frac14c_{\rm d}r^2$. The difference is at least $\frac15c_{\rm d}r^2\ge\frac15c_{\rm d}t'^2$. The errors $C_j(\kappa'+\varepsilon_0+\varepsilon_3)r^2$ are small against it.

*Plaquettes with $\varphi_P<1$.* Let $P'$ be the plaquette for which the minimum in (13) is attained. Then $P'$ is its own minimizer: if $P''$ gave a smaller value at $P'$, the triangle inequality for $d$ would give a smaller value at $P$. So $\varphi_{P'}r(U_{P'})=K_1t'$. Put $x=r(U_{P'})/(K_1t')>1$. Either $r(U_{P'})\ge\varepsilon_3$, and $P'$ is paid with $\Lambda t$, or its direct term is at least $\frac25c_{\rm d}\varphi_{P'}r(U_{P'})^2=\frac25c_{\rm d}K_1^2t'^2x$. We charge the following to $P'$.

1. *Good $P$ assigned to $P'$*: the missing part of their terms and of the rows based at them is at most $C_jt'^2$ each. As $\varphi_P<1$ means $e^{\kappa'd(P,P')}<x$, their number is at most $C\kappa'^{-4}(1+\log x)^4$.
2. *Bad $P$ assigned to $P'$ with $\varphi_Pr(U_P)\ge t'$*: $\frac25c_{\rm d}\varphi_Pr(U_P)^2-\frac14c_{\rm d}t'r(U_P)\ge\frac1{10}c_{\rm d}t'^2$, if $r(U_P)<\varepsilon_3$. Nothing is charged.
3. *Bad $P$ with $\varphi_Pr(U_P)<t'$*: the price is $\frac14c_{\rm d}t'r(U_P)\le\frac14c_{\rm d}t'^2/\varphi_P=\frac14c_{\rm d}t'^2e^{-\kappa'd(P,P')}x$. The sum over $P$ is at most $C\kappa'^{-4}t'^2x$. We also want $c_jt'^2$ for each of them; the number is bounded as in 1.
4. *Bad $P$ with $r(U_P)\ge\varepsilon_3$* have their own payment $\Lambda t$, and their price is at most $\frac12c_{\rm d}t'$.

The total charge to $P'$ is at most $C_j\kappa'^{-4}t'^2(1+\log x)^4+C\kappa'^{-4}t'^2x\le C_j\kappa'^{-4}t'^2x$. For $K_1\ge K_1(j,\kappa')$ it is at most $\frac1{10}c_{\rm d}K_1^2t'^2x$. If $r(U_{P'})\ge\varepsilon_3$, the charge is at most $C_j\kappa'^{-4}t'^2\cdot2/(K_1t')\le C_jt'$, which is at most $\frac12\Lambda t$. The errors with $\kappa'$, $\varepsilon_0$, $\varepsilon_3$ are at most $C_j(\kappa'+\varepsilon_0+\varepsilon_3)\varphi_Pr(U_P)^2$ for bad $P$ and are covered by the direct terms, and at most $C_jt'^2$ for good $P$ with $\varphi_P<1$ and are covered as in 1. This proves (18).

**Step 5: seeds.** Subtract $S_{\rm cl,s}(U)+\Pi'(U)$. What remains of (17) is

```math
\tfrac{c_{\rm d}}4\sum_{\rm free}\lvert k_p-\hat F_p\rvert^2+\tfrac{c_{\rm d}}{20}t\sum_{\rm bad}r(V_p)+\tfrac\alpha{10}\sum_{r(\eta_b)\ge\mathsf Wt}r(\eta_b)^2+c_jt'^2\#\{\text{bad }P\}-\mathrm{Err}.
```

A failed plaquette test has $r(V_p)\ge\delta t$, $\delta=\frac14$. If $p$ is free, $\lvert k_p-\hat F_p\rvert\ge\frac14t(1-t^2)-\frac1{32}t\ge\frac15t$. If $p$ is bad, its part of the second term is at least $\frac1{20}c_{\rm d}t^2$. If $p$ is masked, we use a bad plaquette with a common corner; it serves at most $C$ masked ones. A failed noise test contributes $\frac\alpha{10}\mathsf W^2t^2$, a flagged coarse site at least $\frac14c_jt'^2$ of its plaquettes. All tests and flags of $D_i$ read frozen links and $U$, so $V^\sharp=V$ there. $\square$

*Remark.* If all $r_p(V)\le t$, Theorem 5 contains Theorem 2 of `fluctuation.md`, with a constant $c_j$ that does not depend on $L$.

**Derivatives.** If $U$ has no flagged site within $100b$ of $D_i$, then the derivatives of $\mathcal E^\Pi_i$ in $U$ up to order $R$, at fixed frozen links and tags, in directions of size $t$, are at most $C_L[(1+b)m_i]^C$. The price $\Pi(V)$ and the choice of the branches depend on frozen links only and $\Pi'(U)=0$. The remaining functions are products of kernels, transports and $k(\cdot)$, which are smooth and bounded, and of $\bar a^D(U)$ (`fluctuation.md`, Theorem 1). In (11) $B=k'$ is used, so $\varphi$ does not occur.

## 6. Consequences for the expansion

1. *Norm of the exceptional terms.* The hit norm of $K$ at level $s$ contains the weight of the price:

   ```math
   \lVert K\rVert=\sup_x\sum_{(X,\mathcal F)\ni x}e^{An(X)}\sup_U\Bigl\lvert K_{X,\mathcal F}(U)\,e^{\mathrm{Re}\beta_s\,\Pi_{t_s}(U;\mathcal F)}\Bigr\rvert , \tag{19}
   ```

   $\Pi(U;\mathcal F)$ the sum over the bad plaquettes with corners in $\mathcal F$. The support of an exceptional term contains, with a flagged site, all corners of its bad plaquettes. For terms generated by a step this holds because the support of a seed is a ball of radius $100b$.
2. *One step.* In (6.8) of `expansion.md` the exceptional factors $K_{X,\mathcal F}(V)$ with $\bigcup\mathcal F=\mathrm{Bad}_D(V)$ provide $e^{-\mathrm{Re}\beta\,\Pi(V)}$. The weight (19) of the output requires $e^{+\mathrm{Re}\beta_s\Pi'(U)}$, where $\beta_s=\beta+O(C_L)$, and $\Pi'\le C\#\{\text{bad}\}\,t'$. So $e^{-\mathrm{Re}\beta\,\mathcal E_i}$ is replaced by $e^{-\mathrm{Re}\beta\,\mathcal E_i^\Pi+C_Lt'm_i}$ in (7.3) of `expansion.md`, and (7.4) follows from (12) in place of (E). All other parts of the proof of Theorem 7.4 are unchanged.
3. *First density.* For the plaquette action a bad plaquette has the factor $e^{-\frac12\beta r_p^2}\le e^{-\frac12\beta tr_p}$, which is the price (3) with $c_{\rm d}\le1$ and a remaining factor $e^{-\frac14\beta tr_p}\le e^{-cS^2}$.
4. *Why the linear price can be iterated.* The number of bad plaquettes does not decrease under a step, and a price $c'S^2$ per bad plaquette would lose a constant factor at every level. The price (3) is of first order in the curvature. By (5) a bad fine plaquette contributes at most $C_jL^{-2}r(V_p)$ to the curvatures of the coarse field, so the price of an inherited rough region decreases, and what remains pays for the entropy and for the volume factors of the new step.

## 7. Points that a referee should check first

1. Lemma 1(a) in the smooth branch, and that $g_b$ in (b) is common to all $x$.
2. Lemma 1(d): the two coarse links at a corner use the same frame, also for random choices.
3. (6): the powers $L^{-1}$, $L^{-2}$. They need two fine differences of $\Psi$, that is $j\ge3$, and the vanishing of the sum of $\mathsf Z$ by reflection.
4. Lemma 3, Case 2(ii): the linear terms in $\xi$ vanish exactly by (4). Without this the error would be $C_jt$ and not of second order.
5. Step 1 of Theorem 5: the sums with the two test functions agree on the torus, and the summands differ only near $D_i$.
6. Step 4: the order of the constants $\kappa'$, $K_1$, $L$.

## 8. Review

A second Claude agent, which had not seen how the proof was found, checked the version of commit 94a2a437 by hand. It confirmed Lemmas 1–3, the identity (10), the treatment of large plaquettes and the order of the constants. It found that the first version kept the direct terms of masked plaquettes in (17), took the masks from $V^\sharp$, and did not make $\mathcal E_i$ local. The present text contains the corrections. It also tested Lemmas 1 and 3 numerically in two and three dimensions. A check by the same model family is not an independent review.
