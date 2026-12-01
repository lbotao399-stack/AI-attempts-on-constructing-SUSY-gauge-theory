# Two local cuts in a uniformly massive Majorana integral

The Wilson continuation tracks separation of two rough components in a normalized compact integral with physical Majorana sources. This conditional lemma isolates the fermionic contribution **at a fixed gauge background with a uniform inverse bound**. It gives an exact identity for the additional correlations introduced by gauge integration. The full compact problem also requires control of a covariance of two single-cut weights, the mixed gauge and block factor, physical normalization and sums over components.

The comparison input is [PR #30](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/30) at [commit b1ebb2fb92d7108ac4f4ffd577ae05acd4cd7e9a](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b1ebb2fb92d7108ac4f4ffd577ae05acd4cd7e9a). Applying the lemma to the averaged compact block requires identifying the following hypotheses for the actual two edits, source rows, direct contact term and mass domain.

## Finite-volume hypotheses

Let the spin-color variables live on a finite connected lattice graph with shortest-path distance $d$, including periodic edges when present. Write $P_X$ for orthogonal projection onto the variables supported on $X$. The four Wilson operators are the corners of the affine square

$$
D_{st}=D_{00}+sV_1+tV_2,\qquad 0\le s,t\le 1 .
$$

Each $V_i=P_{X_i}V_iP_{X_i}$ includes both endpoints of every edited hopping term. Put $v_i=\|V_i\|$, $r_i=\operatorname{rank}(V_i)$ and $R=d(X_1,X_2)>0$. All norms are Hilbert-space operator norms. Write $A_{st}=C D_{st}$ for the antisymmetric Majorana matrix in a consistent basis, with $C$ unitary and on-site, $W_i=C V_i$, and $G_{st}=A_{st}^{-1}$. Use the same orientation of the Grassmann basis at every corner.

Assume the following bounds on the entire square.

1. $\|D_{st}^{-1}\|\le 1/m$ for some $m>0$.
2. The hopping range is at most $L\ge1$ graph steps. Both the row sums and the column sums of the norms of the off-site blocks of $D_{st}$ are at most $h>0$.

One sufficient condition for the first hypothesis is $\operatorname{Re}D_{ij}\succeq mI$ at all four corners, since $D_{st}$ is their convex bilinear interpolation. In the dimensionless Wilson operator with Wilson parameter one, the massless part is the sum of a positive covariant Wilson Laplacian and an anti-Hermitian covariant difference. Adding $mI$ gives the required coercivity. In the normalization with one norm-one spin projector per oriented hopping term, $h=8,L=1$ suffice in four dimensions for link replacements by unitary adjoint matrices. Other normalizations, longer-range block pins and cut operations require their own $m,h,L$.

A coarse pin $\kappa Q^*Q$ supplies positivity on the complement of $\ker Q$. A gap for the combined operator on the entire interpolation square requires a separate estimate on all directions. Edits to $Q$ must also preserve the affine-square hypothesis or their mixed derivative must be included.

### A sufficient inverse bound from a path-average coarse pin

Here is one concrete mechanism for the first hypothesis, which can apply even when the bare mass vanishes. Suppose the fine sites are partitioned into blocks $b$ of size $N_b$ and root $z_b$. For each $x\in b$ take a convex combination of unitary parallel transports $T_p$ along paths from $x$ to $z_b$, with weights $\omega_{b,x,p}\ge0$ summing to one at each $b,x$. Assume the actual coarse fermion row has the normalization

$$
(Q f)_b=N_b^{-1/2}\sum_{x\in b,p}\omega_{b,x,p}T_p f_x .
$$

The transports use the same fine links as the Wilson covariant difference. Let $J$ bound all path lengths and $K$ bound $\sup_e\sum_{b,x,p}\omega_{b,x,p}n_e(p)$, where $n_e(p)$ counts traversals of the unoriented edge $e$, with multiplicity. These constants are independent of lattice volume for a fixed finite path stencil and bounded overlap. Then

$$
\|f\|^2\leq \|Qf\|^2+ J K\sum_e\|\nabla_e f\|^2. \tag{P}
$$

For each block, the variance of $T_p f_x$ with weights $\omega_{b,x,p}$ and total weight $N_b$ is minimized about its weighted mean. Its sum of squares there is $\sum_{x\in b}\|f_x\|^2-\|(Qf)_b\|^2$ by unitarity. About the alternative center $f_{z_b}$ it is at most $\sum_{x,p}\omega_{b,x,p}|p|\sum_{e\in p}\|\nabla_e f\|^2$, by telescoping along the path and Cauchy–Schwarz. Sum over blocks to obtain (P). For Wilson parameter $r_W>0$ and $\operatorname{Re}\langle f,D_W(0)f\rangle=(r_W/2)\sum_e\|\nabla_e f\|^2$, this gives

$$
\operatorname{Re}(D_W(m_0)+\kappa Q^*Q)\succeq (m_0+m_*)I,\qquad
m_*=\min\{\kappa,r_W/(2JK)\}, \qquad JK>0,\ \kappa>0 .
$$

This is a gap for the **pinned** operator when $m_0>-m_*$. If $JK=0$, (P) gives $\|f\|\le\|Qf\|$ and one may take $m_*=\kappa$. A different coarse normalization rescales the pin accordingly. This argument requires actual path-average rows, a covering of every fine site, and the stated Wilson Dirichlet form at each corner. It establishes neither an inverse bound for the unpinned physical operator at zero mass nor control of a Schur complement left after integrating out the pin. A polar projection of a matrix average need not be the convex combination used in this proof.

## Fixed-background theorem

Put $\theta=L^{-1}\log(1+m/(2h))$ and $B=2/m$. For all nonempty support sets $X,Y$,

$$
\|P_Y G_{st}P_X\|\le B e^{-\theta d(Y,X)}. \tag{1}
$$

Indeed $T=e^{\theta d(\cdot,X)}$ conjugates $D_{st}$ to an operator differing from $D_{st}$ in norm by at most $h(e^{\theta L}-1)=m/2$, by the block Schur bound on row and column sums. The Neumann series gives $\|(TD_{st}T^{-1})^{-1}\|\le 2/m$. Restricting the output to $Y$ and the input to $X$ proves (1) for $D_{st}^{-1}$. Multiplication by $C^{-1}$ preserves support and norm.

Write $\Delta_{12}f=f_{11}-f_{10}-f_{01}+f_{00}$. Choose a continuous logarithm of the nonzero Pfaffian on the square. Since $\partial_i G=-GW_iG$ and $\det A=(\operatorname{Pf}A)^2$,

$$
\partial_s\partial_t\log\operatorname{Pf}A
 =-\tfrac12\operatorname{Tr}(GW_1GW_2).
$$

The two resolvents in the trace run between opposite supports. Cyclicity allows the trace to be taken on either support. Its magnitude is bounded by the smaller edit rank times the product of the operator norms. Integrating on the square gives

$$
|\Delta_{12}\log\operatorname{Pf}A|\le b,\qquad
b=\tfrac12\min(r_1,r_2)v_1v_2 B^2e^{-2\theta R}. \tag{2}
$$

In particular $\rho_f=\operatorname{Pf}A_{11}\operatorname{Pf}A_{00}/(\operatorname{Pf}A_{10}\operatorname{Pf}A_{01})$ obeys $|\rho_f-1|\le e^b-1$. The estimate also bounds the difference of real log magnitudes.

For source supports $Y,Z$, differentiating twice gives

$$
\|P_Y\Delta_{12}G P_Z\|
\le B^3 v_1v_2\sum_{(i,j)\in\{(1,2),(2,1)\}}
e^{-\theta(d(Y,X_i)+R+d(X_j,Z))}. \tag{3}
$$

The integrand is $GW_1GW_2G+GW_2GW_1G$. Apply (1) to its three resolvents in order.

## Source map and direct contact

Take finitely many Grassmann generators in a fixed order. Let $F_{st}$ map source coordinates into integration coordinates and $H_{st}$ be the antisymmetric direct source contact. With the convention $\exp(\chi^TA\chi/2+\eta^TF^T\chi+\eta^TH\eta/2)$, Grassmann integration gives

$$
Z^f_{st}(\eta)=\operatorname{Pf}A_{st}
  \exp[\tfrac12\eta^TK_{st}\eta],
\qquad K_{st}=H_{st}+F_{st}^TG_{st}F_{st}. \tag{4}
$$

The superscript $T$ is the bilinear transpose. For fixed $F$, (3) applies to each pair of source columns with their respective norms and supports. More generally allow $F_{st}=F_{00}+sL_1+tL_2$ with $P_{X_i}L_i=L_i$. Set $\ell_i=\|L_i\|$ and $M=\sup\|F_{st}\|$. Then

$$
\|\Delta_{12}K-\Delta_{12}H\|
\le 2B e^{-\theta R}(\ell_1+Mv_1/m)(\ell_2+Mv_2/m). \tag{5}
$$

Put $G_i=-GW_iG$, $G_{12}=GW_1GW_2G+GW_2GW_1G$. The mixed derivative of $F^TGF$ consists of $F^TG_{12}F$, four terms $L_i^TG_jF,F^TG_jL_i$ for $i\ne j$, and $L_1^TGL_2,L_2^TGL_1$. Each contains a factor $P_{X_i}GP_{X_j}$. Bound that factor by (1), bound outer resolvents by $1/m$, and integrate. A fixed or additive contact has zero mixed difference. Otherwise the actual $\Delta_{12}H$ must be retained. Nonlinear edits likewise introduce other terms, including $\tfrac12\operatorname{Tr}(G\,\partial_{st}A)$ in the mixed log Pfaffian.

Even Grassmann elements commute, and all four scalar bodies in (4) are nonzero. Thus

$$
\frac{Z^f_{11}(\eta)Z^f_{00}(\eta)}{Z^f_{10}(\eta)Z^f_{01}(\eta)}
 =\rho_f\exp[\tfrac12\eta^T(\Delta_{12}K)\eta]. \tag{6}
$$

For an increasing set $I$ of $2k$ source indices the coefficient is $\rho_f\operatorname{Pf}((\Delta_{12}K)_I)$. Its magnitude is bounded by $e^b\|\Delta_{12}K\|^k$ by squaring the Pfaffian and bounding the determinant of the compression. Odd coefficients vanish. With additive contact and bounded edit and source norms, each coefficient of degree $2k>0$ gains $e^{-k\theta R}$. Summation over different index sets requires a separate summability bound.

## After gauge integration

Let $w_{ij}(U;\eta)=g_{ij}(U)Z^f_{ij}(U;\eta)$ include the gauge, block and normalization factors, and let $\mathcal Z_{ij}(\eta)=\int w_{ij}(U;\eta)\,d\mu(U)$ use a common integration space and reference measure. Assume a single measurable set carries all four unnormalized integrals coefficientwise, with $w_{00},w_{10},w_{01}$ having nonzero scalar bodies almost everywhere on this set. Assume the products below are coefficientwise integrable and the integrated denominators have nonzero scalar body. Set

$$
\langle u\rangle_0=\frac{\int u\,w_{00}(U;\eta)\,d\mu}{\mathcal Z_{00}(\eta)},
\quad x_1=\frac{w_{10}}{w_{00}},\quad x_2=\frac{w_{01}}{w_{00}},
\quad q=\frac{w_{11}w_{00}}{w_{10}w_{01}} .
$$

Writing $\operatorname{Cov}_0(x,y)=\langle xy\rangle_0-\langle x\rangle_0\langle y\rangle_0$, multiplication gives the exact identity

$$
\frac{\mathcal Z_{11}\mathcal Z_{00}}{\mathcal Z_{10}\mathcal Z_{01}}-1
=
\frac{\operatorname{Cov}_0(x_1,x_2)+
      \langle x_1x_2(q-1)\rangle_0}
     {\langle x_1\rangle_0\langle x_2\rangle_0}. \tag{7}
$$

If one or both single-cut weights can vanish pointwise, it suffices for $w_{00}$ to have invertible body on a set carrying all four weights. Replace $x_1x_2(q-1)$ by $w_{11}/w_{00}-x_1x_2$ in (7). This version still requires the integrated denominators and the stated integrability.

At zero source with a nonnegative weight this is ordinary probabilistic covariance. At higher source degrees it is an identity of even Grassmann elements; the expansion of the normalized reference contributes source coefficients too. Equation (6) controls the fermionic factor of $q$. Its gauge/block factor is $g_{11}g_{00}/(g_{10}g_{01})$. The covariance is a separate contribution. For example, on a two-point probability space with equally likely $u=\pm1$, choose $x_1=x_2=1+\delta u$, $0<\delta<1$, and $q=1$. The normalized connected ratio equals $\delta^2$ at any assigned separation.

The constants in (1)–(6) are independent of the total volume for fixed $m,h,L$, edit ranks and source norms. A gap tending to zero can make the prefactors and decay length diverge. Growing components can increase the ranks. Connecting these formulas to the Wilson continuation requires identifying the cut interpolation, controlling the full inverse along it, estimating the normalized gauge covariance and source coefficients in (7), and controlling sums over connected rough components at the required scales. This lemma on its own awards no construction points.
