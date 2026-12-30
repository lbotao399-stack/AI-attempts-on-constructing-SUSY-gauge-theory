# The one-loop scalar of the gauge field

**Status.** All statements rest on one hypothesis about the *classical* action, (J) in §1: its Taylor expansion at the flat field up to degree four has exponentially decaying, gauge covariant kernels with bounds uniform in the level. (J) is trivial at the first level. For lower levels it belongs to the classical recursion, like (A) and (C) of [expansion.md](expansion.md). **It is not proved here.** Given (J):

| old input | status |
|---|---|
| `in:ch4-loop` (ch04) | **proved with other constants** (Theorem 1, Corollary 1): $\lVert\mathsf r_s\rVert\le C'_j+C_jL^{-2}\lVert\mathsf r_{s+1}\rVert$, no part proportional to the action, and $\lvert u_{g,s}+\frac{11}{3\pi^2}\log L\rvert\le C'_j$, where $C'_j$ may depend on $L$. The old text has $C_jL^4$ and $C_j$, with $C_j$ independent of $L$. This is not proved, and it is not used (§0) |
| `inp:ch6-end` (ch06) | **proved** (Theorems 2, 3) |
| telescoped sum | **proved** (Corollary 1): $\bigl\lvert\sum_{i\le s<t}u_{g,s}+\frac{11}{3\pi^2}\log M_{i,t}\bigr\rvert\le C'_{J_i}+C'_{J_t}$ |
| `ext:ch5-lowgauge` (ch05) | loop order **proved** from (J), (A), (F), (P) (Theorem 4). The classical order is the sharpened form (C′) of hypothesis (C), stated in §7, **not proved here** |

The coefficient $\frac{11}{3\pi^2}$ is derived in §6 and was confirmed by two independent calculations (§8). The November 2026 manuscript was not used.

## 0. What the later text uses

1. ch04, `thm:stationary`(ii) and ch06, trajectory: $c_{s+1}=c_s-u_{g,s}-u_{f,s}$ and the sum of the $u_{g,s}$ over an interval, with an error that depends on the constants of the two *endpoints* only. These constants are absorbed by the delays, $C'_j\le(\log x_s)^{1/100}$. So they may depend on $L(j)$ and on the neighbouring block lengths.
2. ch05: $\lvert u_{g,s}\rvert\le C_L$ for one step; $S_{\rm loop,s}$ is a local function with $\sum\lvert S_{{\rm loop},X}\rvert\le p\,t^2$, uniformly in $s$. This needs a bound of $\mathsf r_s$ uniform in $s$, for which $C_jL^{-2}\le\frac12$ is enough.
3. ch05, generated terms: the terms of order $g^0$ (fields of degree 2) after one step are $-u_{g,s}S_{\rm cl,s}-S_{\rm loop,s}$ up to $p\,g^3$.
4. ch06: the integrand near $p=0$, and the telescoping identity.

## 1. Setting

$\lvert X\rvert^2=\langle X,X\rangle=-\frac12\operatorname{Tr}X^2$. Then $\operatorname{ad}X$ has the eigenvalues $0,\pm2i\lvert X\rvert$, and $-\operatorname{tr}(\operatorname{ad}X)^2=8\lvert X\rvert^2=C_{\rm ad}\lvert X\rvert^2$. All lattices in §§1–6 are infinite. $L=L_{s+1}$, $j=J_{s+1}\ge3$. $C_j$ depends on $j,\alpha$. $C'_j$ depends on $j,\alpha$, on $L$ and on the constants of (J). $d_k$ is the coboundary on $k$-cochains, $d_k^\dagger$ its transpose (boundary).

**Classical action.** $\mathcal S_N(U)=\sum_p\frac12r_p(U)^2$, and

```math
\mathcal S_s(U)=\operatorname{crit}_V\ E_s(V,U),\qquad E_s(V,U)=\mathcal S_{s+1}(V)+\alpha\sum_b\mathsf s\bigl(U_bQ_b(V)^{-1}\bigr), \tag{1}
```

the critical value near the flat field, read as an identity of Taylor expansions at $U=1$ up to degree four in $\mathsf b=\log U$.

**(J)** Let $k_p=\frac12(U_p-U_p^\dagger)$. There are constants $C'_j,c'_j$, independent of $s$ and $N$, with

```math
\mathcal S_s=\tfrac12\sum_{p,p'}\mathsf H_s(p,p')\langle k_p,\mathrm{Ad}(U(\gamma_{pp'}))k_{p'}\rangle+T_{3,s}+T_{4,s}+O(\text{degree }5). \tag{2}
```

$\mathsf H_s$ is the metric of `linear-flow.md`. $T_{m,s}$ is a sum over sites $o$ of polynomials of degree $m$ in the transported curvatures $\mathrm{Ad}(U(\gamma_{o,p}))k_p$. Its coefficients are invariant under translations and constant colour rotations. Their absolute values, with weight $e^{c'_j\operatorname{diam}}$, have a sum at most $C'_j$ for fixed $o$. $\mathcal S_s$ is invariant under gauge transformations and signed permutations.

For $s=N$, (J) holds with $\mathsf H=1$, $T_3=0$, $T_4=\frac18\sum\lvert k_p\rvert^4$, because $r_p^2(1-\frac14r_p^2)=\lvert k_p\rvert^2$.

**Fluctuation determinant.** $V_*(U)$ is the critical point in a slice. $\mathsf F_s(U)$ is the Hessian of $a\mapsto E_s(e^{a}V_*(U),U)$ on the non-tree links. In this chart the Haar density is $1+O(\lvert a\rvert^2)$ and does not contribute to the one-loop term. In the chart $e^a\bar V$ of ch04 the same number is $\frac12\log\det$ minus the logarithm of the Haar Jacobian, by the uniqueness of the Laplace expansion. Put

```math
W_s(U)=\tfrac12\sum_e\operatorname{tr}\bigl[\log\mathsf F_s(U)-\log\mathsf F_s(1)\bigr]_{ee}. \tag{3}
```

At $U=1$, $\mathsf F_s(1)$ is the form of [fluctuation.md](fluctuation.md), Theorem 1, for all links active and without cut: $K_0^{-1}\le\mathsf F_s(1)\le K_0$ with exponential decay, $K_0$ depending on $j,L$.

*Independence of the slice.* In two slices the critical points are related by a gauge transformation that is $1$ at the roots. As $E_s$ is invariant under these and $V_*$ is a critical point, the Hessian on all links annihilates $\mathcal D u$ for $u|_{\rm roots}=0$. The change from one slice to the other is $a\mapsto a+\mathcal Du(a)$, and it has determinant $\pm1$ because the matrix of $u\mapsto(\mathcal Du)|_{\rm tree}$ is triangular with orthogonal diagonal blocks. So $W_s$ does not depend on the slice, and it has all symmetries of the lattice.

**Quadratic part.** Superscripts $[m]$ denote the part of degree $m$ in $\mathsf b$.

**Lemma 1 (chains).** Let $A$ be a translation invariant matrix from $k$-cochains to a finite number of functions per site, $\lvert A(o,c)\rvert\le C e^{-cd(o,c)}$, $k\ge1$, $Ad_{k-1}=0$. Then $A=A'd_k$ with $A'$ of the same type and a smaller rate. For $k=0$ the same holds if $\sum_cA(o,c)=0$.

*Proof.* The row $o$ of $A$ is a $k$-chain $z_o$ with $\partial z_o=0$. Contract $\mathbb Z^4$ to $o$ along the axes in a fixed order. This gives linear maps $h_o$ from $k$-chains to $(k+1)$-chains with $\partial h_o+h_o\partial=1$ for $k\ge1$, and $\partial h_o=1-o\cdot\mathrm{(sum)}$ for $k=0$. $h_o$ of a cell at distance $r$ is a sum of at most $C(1+r)$ cells within distance $r+1$ of $o$. So $z_o=\partial h_oz_o$, and $h_oz_o$ converges and decays. $\square$

**Lemma 2 (curvature form).** Let $q$ be a real quadratic form on link fields, invariant under translations and signed permutations, with exponentially decaying kernel, colour scalar, and $q(\mathsf b+d_0u)=q(\mathsf b)$. Then $q(\mathsf b)=\frac12\langle d_1\mathsf b,\rho\,d_1\mathsf b\rangle$ with a symmetric, invariant, exponentially decaying $\rho$. The symbol at $p=0$ is $\hat\rho(0)=\mathfrak m\cdot1$ with a number $\mathfrak m$ which depends on $q$ only.

*Proof.* Let $q=\frac12\langle\mathsf b,\mathsf q\,\mathsf b\rangle$; $\mathsf qd_0=0$. By Lemma 1, $\mathsf q=\mathsf cd_1$. Next $d_0^\dagger\mathsf cd_1=0$, so $d_0^\dagger\mathsf c=\mathsf md_2$. For a 3-cell $c$ let $\sigma(c)=\sum_x\mathsf m(x,c)$. By translation invariance it depends on the orientation of $c$ only. We may average $\mathsf c,\mathsf m$ over the symmetries. A reflection of an axis contained in $c$ reverses the sign of the cochain, so $\sigma=0$. By Lemma 1 for $k=0$, applied to columns, $\mathsf m=d_0^\dagger\mathsf x$ with decaying $\mathsf x$. Replace $\mathsf c$ by $\mathsf c-\mathsf xd_2$. This does not change $\mathsf cd_1$, and now $d_0^\dagger\mathsf c=0$. By Lemma 1, applied to $\mathsf c^\dagger$, $\mathsf c=d_1^\dagger\rho$. Average $\rho$ over transposition and symmetries. $\hat\rho(0)$ is a matrix in the six orientations. If two orientations differ, there is an axis contained in one of them only, and the reflection of this axis changes the sign of the matrix element. Permutations exchange the diagonal elements. For $\mathsf b=\varepsilon X\cos(\tau x_0)$ in direction $1$, $q$ per site is $\frac14\varepsilon^2(\mathfrak m\tau^2+O(\tau^4))$. So $q$ determines $\mathfrak m$. $\square$

For $q$ as in Lemma 2 we call $\mathfrak r[q]=\mathfrak m$ the *response* of $q$. By $\mathsf H_s(0)=1$ and (2)

```math
\mathfrak r[\mathcal S_s^{[2]}]=1 . \tag{4}
```

The norm of $q$ is that of $\rho$: $\lVert\rho\rVert=\sup_p\sum_{p'}\lvert\rho(p,p')\rvert(1+d(p,p'))^2e^{c\,d(p,p')}$, with a rate $c=c_j\le\frac14\kappa_j$ at most the rate that Lemma 2 gives below for $W_s$.

## 2. The recursion

**Theorem 1.** Assume (J). There is a constant $C'_j$ such that $W_s^{[1]}=0$, and $W_s^{[2]}$ satisfies the hypotheses of Lemma 2 with a form $\rho^W_s$, $\lVert\rho_s^W\rVert\le C'_j$, uniformly in $s,N$. Put

```math
u_{g,s}=\mathfrak r[W_s^{[2]}],\qquad \mathsf r_N=0,\qquad\mathsf r_s=\bigl[W_s+\mathsf r_{s+1}\circ V_*\bigr]^{[2]}-u_{g,s}\,\mathcal S_s^{[2]} . \tag{5}
```

Then $\mathsf r_s=\frac12\langle d_1\mathsf b,\rho_sd_1\mathsf b\rangle$ with $\hat\rho_s(0)=0$ (no part proportional to the action), $\lvert u_{g,s}\rvert\le C'_j$, and

```math
\lVert\rho_s\rVert\le C'_j+C_jL^{-2}\lVert\rho_{s+1}\rVert . \tag{6}
```

*Consequence.* If $C_jL(j)^{-2}\le\frac12$, then $\lVert\rho_s\rVert\le\sum_{u\ge s}2^{-(u-s)}C'_{J_{u+1}}$. On an interval of constant index, a finite number $r(j)$ of levels after the transition from $j+1$, the bound is $3C'_j$, as in `thm:stationary`, step 4. The rate $c$ need not decrease with $s$.

*Proof.* *Kernels.* By (J) the Taylor coefficients of $\mathcal S_{s+1}(e^{a}e^{A})$ in $(a,A)$ up to degree four are kernels with exponential decay. The same holds for the noise term by `predictor.md`, Lemma A4 (finite range). The critical equation in the slice has the linear part $\mathsf F_s(1)$, whose inverse decays exponentially. So $V_*(e^{\mathsf b})=e^{A}$, $A=A^{[1]}+A^{[2]}+\dots$, with decaying kernels, and $\mathsf F_s(e^{\mathsf b})$ has decaying kernels up to degree two in $\mathsf b$. By $\log\mathsf F=\int_0^\infty\bigl((1+v)^{-1}-(\mathsf F+v)^{-1}\bigr)dv$, $W_s^{[2]}$ is a quadratic form with decaying kernel. All constants are $C'_j$. By colour invariance $W^{[1]}_s=0$ and $W^{[2]}_s$ is a colour scalar. $W_s$ is invariant under coarse gauge transformations. Since $W_s^{[1]}=0$, the quadratic part is invariant under $\mathsf b\mapsto\mathsf b+d_0u$. Apply Lemma 2.

*Inherited part.* $[\mathsf r_{s+1}\circ V_*]^{[2]}(\mathsf b)=\mathsf r_{s+1}(A^{[1]})$, and $A^{[1]}=\mathsf A_0\mathsf b$ up to a gradient. So it is $\frac12\langle d_1'\mathsf b,\Psi^\dagger\rho_{s+1}\Psi\,d_1'\mathsf b\rangle$, $\Psi=\Psi_{\rm g}$ of `linear-flow.md`, Theorem 2(c), $\lvert\nabla^i\Psi(x,P)\rvert\le C_jL^{-2-i}e^{-\kappa_j\lvert x/L-P\rvert}$ for $i\le2\le j-1$. The moment vanishes: for the wave of Lemma 2, $\Psi d_1'\mathsf b=d_1\mathsf A_0\mathsf b$ consists of the principal alias, with momentum $\tau/L$, where $\hat\rho_{s+1}=O(\tau^2)$, and of aliases with amplitude $O(\tau^j)$. So $\mathsf r_{s+1}(\mathsf A_0\mathsf b)=O(\tau^4)$ per site. With (4) and the definition of $u_{g,s}$, $\hat\rho_s(0)=0$.

*Contraction.* Write the row of $\rho_{s+1}$ at a plaquette with centre $x$ as $\rho(x,x')$, matrices in the orientations. $\sum_{x'}\rho(x,x')=0$. The first moments $\sum_{x'}\rho_{\alpha\beta}(x,x')(x'-x)_\nu$ vanish too: if $\alpha=\beta$, reflect all axes; if $\alpha\ne\beta$, at least two axes lie in exactly one of $\alpha,\beta$, and one of them is not $\nu$; reflect it. So in $\sum_{x,x'}\Psi(x,P)\rho(x,x')\Psi(x',P')$ we may subtract from $\Psi(x',P')$ its Taylor polynomial of degree one at $x$. The remainder is at most $C\lvert x-x'\rvert^2$ times the maximum of $\lvert\nabla^2\Psi(\cdot,P')\rvert$ on the box spanned by $x,x'$, hence at most $C_jL^{-4}\lvert x-x'\rvert^2e^{\kappa_j\lvert x-x'\rvert/L}e^{-\kappa_j\lvert x/L-P'\rvert}$. Let $D=\lvert P-P'\rvert\le\lvert P-x/L\rvert+\lvert x/L-P'\rvert$. With $c\le\frac14\kappa_j$ the weight $(1+D)^2e^{cD}$ is paid by half of the two exponentials. The factor $e^{\kappa_j\lvert x-x'\rvert/L}$ is paid by the weight of $\rho_{s+1}$ if $L\ge\kappa_j/c$. This is a condition $L\ge L(j)$ if $c$ is fixed depending on $j$ only; if $c$ depends on $L$, replace $\kappa_j$ in the bound of $\Psi$ by $4c$ first. Sum over $P'$, $x'$, $x$. There are $L^4$ points $x$ per coarse cell:

```math
L^4\cdot C_jL^{-2}\cdot C_jL^{-4}\,\lVert\rho_{s+1}\rVert=C_jL^{-2}\lVert\rho_{s+1}\rVert .
```

The generated part is $\rho^W_s-u_{g,s}\mathsf H_s$. $\square$

(If $c$ has to be taken smaller than $c_j$, the constant in front of $L^{-2}$ contains $c^{-8}$ from the sums over $P'$ and $x$ only if all of the decay of $\Psi$ is given up. Use only the fraction $4c$ of the decay for the weight and the rest, at least $\frac12\kappa_j$, for the sums. Then $C_j$ remains independent of $L$.)

## 3. Responses on fibres

Let $U^\varepsilon=\exp(\varepsilon\mathsf b)$, $\mathsf b=X\cos(\tau x_0)$ on links in direction $1$, $\lvert X\rvert=1$. Operators built from $U^\varepsilon$ commute with translations in the directions $1,2,3$ and split into fibres with fixed momentum $p_3$. For such an operator $A(\varepsilon)$, positive at $\varepsilon=0$, let $\Lambda_A(p_3,\tau)$ be the coefficient of $\varepsilon^2$ in the trace per site of $\log A(\varepsilon)$ on the fibre $p_3$ (the mean over $x_0$, and the integral $\int\frac{dp_1dp_2}{(2\pi)^2}$, of the colour and index trace), and

```math
\mathfrak r[A;p_3]=\lim_{\tau\to0}\frac4{\tau^2}\Lambda_A(p_3,\tau). \tag{7}
```

If $A(\varepsilon)$ has a gap uniform in $p_3$, then $\int_{-\pi}^\pi\frac{dp_3}{2\pi}\mathfrak r[A;p_3]$ is the response of the quadratic part of $\operatorname{Tr}\log A$ in the sense of §1.

**Two classes.** Let $\phi(x,y)$ be the integral of $\mathsf b/X$ along a fixed path from $x$ to $y$ of length $\le C(1+\lvert x-y\rvert)$. Two choices of the paths change $\phi$ by a flux, which is $O(\tau(1+\lvert x-y\rvert)^2)$ because $d_1\mathsf b=O(\tau)$. A family $A(\varepsilon)$ is in $\mathcal G$ if its kernel is

```math
e^{\varepsilon\phi(x,y)\operatorname{ad}X}\bigl[A^0(x,y)+\varepsilon A^1(x,y)+\varepsilon^2A^2(x,y)+O(\varepsilon^3)\bigr],\qquad A^1=O(\tau),\ A^2=O(\tau^2), \tag{8}
```

with exponentially decaying $A^i$ which commute with $\operatorname{ad}X$; the $O$ refer to a norm with exponential weight. It is in $\mathcal N$ if in addition $A^0=0$, $A^1=O(\tau^2)$, $A^2=O(\tau^3)$. By the last remark about fluxes both classes do not depend on the paths.

**Lemma 3.** (a) $\mathcal G$ is closed under products, adjoints, and inverses if $A^0$ has a decaying inverse. $\mathcal N$ is an ideal in $\mathcal G$. (b) Gauge covariant local functions of $U^\varepsilon$ with values in operators, with kernels as in (J), are in $\mathcal G$. (c) If $A\in\mathcal G$ has a decaying positive $A^0$ with decaying inverse and $\delta\in\mathcal N$, then $\mathfrak r[A+\delta;p_3]=\mathfrak r[A;p_3]$.

*Proof.* (a) $\phi(x,y)+\phi(y,z)-\phi(x,z)$ is a flux $h=O(\tau(1+\lvert x-y\rvert+\lvert y-z\rvert)^2)$, and $e^{\varepsilon h\operatorname{ad}X}=1+\varepsilon h\operatorname{ad}X+\frac12\varepsilon^2h^2(\operatorname{ad}X)^2+\dots$. The powers of distances are paid by the decay. Inspect the orders. For the inverse multiply $A$ by the kernel $e^{\varepsilon\phi\operatorname{ad}X}(A^0)^{-1}$. The product is $1$ plus terms of the orders in (8); expand the Neumann series up to $\varepsilon^2$. (b) A covariant kernel is a transport times a function of transported curvatures. In an abelian field the curvatures are $\varepsilon d_1\mathsf b=O(\varepsilon\tau)$, and a term of degree $m$ in them is $O(\varepsilon^m\tau^m)$. (c) $\operatorname{Tr}\log(A+\delta)-\operatorname{Tr}\log A=\int_0^1\operatorname{Tr}(A+v\delta)^{-1}\delta\,dv$. The operator in the trace is in $\mathcal N$. On the diagonal the phase is $1$, so the coefficient of $\varepsilon^2$ is $O(\tau^3)$. $\square$

*Remarks.* The limit (7) exists: on a fibre where $A^0$ has a gap, $\Lambda_A$ is analytic in $\tau$ near $0$, even in $\tau$ by reflection, and by the argument of (c) it is $O(\tau^2)$. Further $\mathfrak r[AB]=\mathfrak r[A]+\mathfrak r[B]$ and block determinants factorize, because these are identities for traces per site.

## 4. The endpoint function

For a field $U$ let $\mathcal H_s(U)$ be the Hessian of $a\mapsto\mathcal S_s(e^aU)$ and $(\mathcal D_Uw)_e=w(x)-\mathrm{Ad}(U_e)w(x+\hat\mu)$ the derivative of the gauge transformations. Put

```math
f_s(p_3)=\tfrac12\mathfrak r\bigl[\mathcal H_s+\mathcal D\mathcal D^\dagger;p_3\bigr]-\mathfrak r\bigl[\mathcal D^\dagger\mathcal D;p_3\bigr],\qquad
\mathsf P_s(\theta)=\int_{\theta<\lvert p_3\rvert<\pi}\frac{dp_3}{2\pi}f_s(p_3). \tag{9}
```

At $\varepsilon=0$ the symbols are $d_1^\dagger\mathsf H_sd_1+d_0d_0^\dagger\ge c_j\delta(p)$ and $\delta(p)$. So for $p_3\ne0$ there is a gap, depending on $p_3$, the inverses decay in the directions $0,1,2$, and $f_s$ is defined.

**Theorem 2 (`inp:ch6-end`(ii)).** Assume (J). For $p_3\notin2\pi\mathbb Z$, with $q_l=(p_3+2\pi l)/L$,

```math
\tfrac12\mathfrak r[\mathsf F_s;p_3]+f_s(p_3)=\frac1L\sum_{l=0}^{L-1}f_{s+1}(q_l), \tag{10}
```

and consequently

```math
u_{g,s}=\lim_{\theta\downarrow0}\bigl\{\mathsf P_{s+1}(\theta)-\mathsf P_s(L\theta)\bigr\}. \tag{11}
```

*Proof.* **Step 1: an algebraic identity.** Let $J=J^\dagger$ and $\mathsf D$ be matrices with $J\mathsf D=0$. For $R$ with $R\mathsf D$ invertible put $\mathfrak Q(J,R)=\frac12\log\det(J+R^\dagger R)-\log\lvert\det R\mathsf D\rvert$. Then $\mathfrak Q(J,R)$ does not depend on $R$. Indeed, for a second $R'$ let $S=1+\mathsf D(R\mathsf D)^{-1}(R'-R)$. Then $RS=R'$ and $JS=J$, so $S^\dagger(J+R^\dagger R)S=J+R'^\dagger R'$. And $\det S=\det(1+(R'-R)\mathsf D(R\mathsf D)^{-1})=\det R'\mathsf D/\det R\mathsf D$.

**Step 2: the joint Hessian.** Let $U=U^\varepsilon$, $V_*=V_*(U)$. Let $J$ be the Hessian of $(a,v)\mapsto E_s(e^aV_*,e^vU)$ on all fine and coarse links, and $\mathsf Dw=(\mathcal D_{V_*}w,\mathcal D_U(w|_{\rm roots}))$ for fine functions $w$. $E_s$ is invariant under the gauge transformations generated by $\mathsf D$. We use two operators,

```math
R_2(a,v)=\mathcal D_{V_*}^\dagger a,\qquad R_1^\kappa(a,v)=\bigl(\sqrt\kappa\,a|_{\rm tree},\ \mathcal D_U^\dagger v\bigr).
```

*Elimination with $R_1^\kappa$.* $R_1^\kappa\mathsf Dw=(\sqrt\kappa(\mathcal D_{V_*}w)|_{\rm tree},\mathcal D_U^\dagger\mathcal D_Uw|_{\rm roots})$. The unknowns are $w$ off the roots and $w|_{\rm roots}$. The matrix is block triangular, and the tree block is triangular with orthogonal diagonal blocks. So $\log\lvert\det R^\kappa_1\mathsf D\rvert=\log\det\mathcal D_U^\dagger\mathcal D_U+\mathrm{const}(\kappa)$. As $\kappa\to\infty$, $\log\det(J+R_1^{\kappa\dagger}R^\kappa_1)-\mathrm{const}(\kappa)$ tends to the logarithm of the determinant of $J+\mathcal D_U\mathcal D_U^\dagger$ on the space $a|_{\rm tree}=0$. Its $aa$-block is $\mathsf F_s(U)$. The Schur complement of this block in $J$ is the Hessian of the critical value $\mathcal S_s(e^vU)$, that is $\mathcal H_s(U)$, because $a=0$ is a critical point at $v=0$. So we obtain

```math
\tfrac12\log\det\mathsf F_s+\tfrac12\log\det(\mathcal H_s+\mathcal D_U\mathcal D_U^\dagger)-\log\det\mathcal D_U^\dagger\mathcal D_U . \tag{12}
```

*Elimination with $R_2$.* $R_2\mathsf D=\mathcal D_{V_*}^\dagger\mathcal D_{V_*}$. Let $U_bQ_b(V_*)^{-1}=e^{n_b}$. The $vv$-block of $J$ is $\alpha\cos\lvert n_b\rvert$, diagonal. The Schur complement of this block is $\mathcal H_{s+1}(V_*)+\mathcal D_{V_*}\mathcal D_{V_*}^\dagger+\delta'$, where $\delta'$ comes from the noise term. If $n=0$, the noise term is $\frac\alpha2\lvert v-\mathcal Q a\rvert^2$ up to third order, with $\mathcal Q$ the derivative of $\log Q(e^aV_*)Q(V_*)^{-1}$, and $\delta'=0$. In general $\delta'$ is covariant, local, analytic in $n$ and zero for $n=0$. So we obtain

```math
\tfrac12\log\det(\mathcal H_{s+1}(V_*)+\mathcal D_{V_*}\mathcal D^\dagger_{V_*}+\delta')-\log\det\mathcal D_{V_*}^\dagger\mathcal D_{V_*}+\tfrac12\sum\log\det(\alpha\cos\lvert n_b\rvert). \tag{13}
```

*(If $\tau\in2\pi\mathbb Q$ and $p_1,p_2,p_3$ are fixed, all these are finite matrices.)*

**Step 3: corrections.** $V_*$ is critical in $a$, but the derivative of $E_s$ in $v$ is $G=D\mathcal S_s(U)\ne0$. So $J\mathsf D\ne0$. Differentiating the invariance of $E_s$ twice, we see that $J\mathsf D$ is a local covariant operator linear in $G$. By invariance under rotations about $X$, $G$ is a multiple of $X$; under a rotation $X\mapsto-X$ it is odd in $\varepsilon$; so $G=\varepsilon G_1+O(\varepsilon^3)$, and $G_1=d_1^\dagger\mathsf H_sd_1\mathsf b=O(\tau^2)$. In (8) the operator $J\mathsf D$ has the first coefficient $O(\tau^2)$, and a second coefficient which is a product of $G_1$ with a curvature, $O(\tau^3)$. So $J\mathsf D\in\mathcal N$. The derivative of the noise term in $v$ is the whole of $G$, and it equals $\alpha\frac{\sin\lvert n\rvert}{\lvert n\rvert}n$. So $n=O(\varepsilon\tau^2)$, odd in $\varepsilon$, and $\delta'\in\mathcal N$, while $\log\cos\lvert n\rvert$ has the coefficient $O(\tau^4)$.

Here all kernels refer to the joint lattice of fine and coarse links. The phases are taken along the tree to the root, then along a coarse path with the potential $\mathsf b$, then along the tree. The potential of $V_*$ is $\log V_*=\varepsilon A+O(\varepsilon^3)$, and its curvature $d_1A=\Psi d_1'\mathsf b$ is $O(\tau)$. The transport of $V_*$ along a root-to-root path differs from $\mathsf b$ by such curvatures and by $n$. So covariant functions of $(V_*,U)$ are in $\mathcal G$, and the restriction to $a|_{\rm tree}=0$ only restricts the set of indices.

Let $\mathsf P^\perp=1-\mathsf D(R_2\mathsf D)^{-1}R_2$ and $J^\flat=\mathsf P^{\perp\dagger}J\mathsf P^\perp$. Then $J^\flat\mathsf D=0$. For $p_3\ne0$ the inverse of $R_2\mathsf D$ decays and is in $\mathcal G$. Each term of $J^\flat-J$ contains $J\mathsf D$ or its adjoint. So $J^\flat-J\in\mathcal N$. Apply Step 1 to $J^\flat$, $R_1^\kappa$ and $R_2$. Both determinants with $J^\flat$ have the same response as those with $J$, by Lemma 3(c). (At $\varepsilon=0$, $J+R^\dagger R$ is positive with a gap on the fibre $p_3\ne0$ in both cases: a null vector $(a,v)$ of $J$ satisfies $d_1a=0$ and $v=Q_ra$, so it is $\mathsf Dw$.) Hence the responses of (12) and (13) on the coarse fibre $p_3$ agree:

```math
\tfrac12\mathfrak r[\mathsf F_s;p_3]+f_s(p_3)=\mathfrak r\bigl[\tfrac12\log\det(\mathcal H_{s+1}+\mathcal D\mathcal D^\dagger)(V_*)-\log\det\mathcal D^\dagger\mathcal D(V_*);\,p_3\bigr]. \tag{14}
```

**Step 4: the background $V_*$.** The right side of (14) is the coefficient of a quadratic form $\lambda(A,A)$ in the fine potential $A$. It is gauge invariant, so we take $A=\mathsf A_0\mathsf b$. The coarse fibre $p_3$, integrated over $p_1,p_2$, consists of all fine momenta with $q_3\in\lbrace q_l\rbrace$. So $\lambda$ commutes with fine translations and is diagonal in the momentum of $A$. The momenta are $(\pm\tau e_0+2\pi l)/L$. By `linear-flow.md`, Theorem 2(b), the aliases $l\ne0$ have amplitude $O(\tau^j)$, $j\ge2$. $\lambda$ is bounded at fixed $p_3$. So they contribute $O(\tau^4)$. The principal alias has the amplitude $L^{-1}e_1+O(\tau)$. The component along $e_0$ is a gradient, those along $e_2,e_3$ vanish by reflection. So it is a wave as in §3 with $\varepsilon/L$, $\tau/L$ in place of $\varepsilon,\tau$, up to relative errors $O(\tau)$. A coarse site has $L^4$ fine sites, and $L^4\cdot L^{-2}\cdot L^{-2}=1$. The measure $\frac{dq_3}{2\pi}$ on the fine zone becomes $\frac{dp_3}{2\pi}\frac1L\sum_l$. This proves (10).

**Step 5: the cut.** By Lemma 2 and (3), $u_{g,s}=\int\frac{dp_3}{2\pi}\frac12\mathfrak r[\mathsf F_s;p_3]$, and the integrand is bounded, since $\mathsf F_s(1)$ has a gap. So $u_{g,s}$ is the limit of the integral over $L\theta<\lvert p_3\rvert<\pi$. By (10) this integral is

```math
\int\frac{dq_3}{2\pi}f_{s+1}(q_3)1[\operatorname{dist}(Lq_3,2\pi\mathbb Z)>L\theta]-\mathsf P_s(L\theta)=\mathsf P_{s+1}(\theta)-O(\theta)-\mathsf P_s(L\theta).
```

The error is the integral over the neighbourhoods of $q_3=2\pi l/L$, $l\ne0$, of width $2\theta$, where $f_{s+1}$ is bounded. $\square$

## 5. The endpoint asymptotics

Write $f_s(p_3)=\int\frac{dp_0dp_1dp_2}{(2\pi)^3}\mathcal I_s(p)$. $\mathcal I_s$ is obtained from second-order perturbation theory: with $A(\varepsilon)=A_0+\varepsilon A_1+\varepsilon^2A_2$, here with ordinary (not covariant) Taylor coefficients and momentum $p$ entering the first propagator,

```math
\tfrac4{\tau^2}\bigl\{\operatorname{tr}A_0^{-1}A_2-\tfrac12\operatorname{tr}A_0^{-1}A_1A_0^{-1}A_1\bigr\},\qquad\tau\to0 \tag{15}
```

(the coefficient of $\tau^2$, the coefficient of $\tau^0$ being integrated to zero).

**Theorem 3 (`inp:ch6-end`(i)).** Assume (J). Let $r=\lvert p\rvert$, $\omega=p/r$. Uniformly in $s$ and $N$

```math
\mathcal I_s(p)=4C_{\rm ad}\,r^{-4}\bigl(\omega_1^2-4\omega_1^2\omega_0^2-1\bigr)+O(C'_jr^{-3})\quad(r\le r_0),\qquad\lvert\mathcal I_s(p)\rvert\le C'_j\quad(r\ge r_0), \tag{16}
```

and

```math
\Bigl\lvert\mathsf P_s(\theta)+\frac{11}{3\pi^2}\log\frac1\theta\Bigr\rvert\le C'_j\qquad(0<\theta\le1). \tag{17}
```

*Proof.* *Order of the vertices.* Consider the operator $A=\mathcal H_s+\mathcal D\mathcal D^\dagger$ or $\mathcal D^\dagger\mathcal D$ at $U^\varepsilon$. Its Taylor coefficients $A_0,A_1,A_2$ in $\varepsilon$ have exponentially decaying kernels, so their symbols are analytic in $p$ and $\tau$ in a fixed strip, bounded by $C'_j$. We determine the lowest terms at $p=\tau=0$. Give a field ($\mathsf b$ or $a$) the order one and a difference operator the order one. Expand the action (2) in products of fields and their differences; replacing a field at a site by the field at another site costs a difference. $k_p$ begins with order two: $\partial\mathsf b$ and $[\mathsf b,\mathsf b]$. So $T_3$, $T_4$ have order at least $6$, $8$. In the first term of (2) we may put $p'$ at $p$, at the cost of one more order. By $\hat{\mathsf H}_s(0)=1$ it is $\frac12\sum\lvert k_p\rvert^2$ up to order $\ge5$, and this is the continuum action $\frac12\int\sum_{\mu<\nu}\lvert F_{\mu\nu}\rvert^2$ up to order $\ge5$. The chart $e^aU$ changes $\log$ of the link from $a+\mathsf b$ by $\frac12[a,\mathsf b]+\dots$, of order two in place of one, which again contributes to order $\ge5$ only. A term of order $m$ with two factors $a$ and $i$ factors $\mathsf b$ gives a contribution to $A_i$ which is homogeneous of degree $m-2-i$ in $(p,\tau)$. So $A_0,A_1,A_2$ begin with the homogeneous continuum terms of degree $2,1,0$, with errors of degree $3,2,1$. The same is true for $\mathcal D\mathcal D^\dagger$, $\mathcal D^\dagger\mathcal D$.

*Integrand.* $A_0(p)\ge c_j\delta(p)\ge c_jr^2$, and $A_0^{-1}$ is its continuum value, $r^{-2}$, plus $O(C'_jr^{-1})$. For fixed $p\ne0$ and $\tau\to0$ expand (15) to the order $\tau^2$. The leading terms are homogeneous of degree $-4$ in $p$, and each error raises the degree by one. This gives (16) with the integrand of the continuum operators, computed in §6. For $r\ge r_0$ all factors are bounded.

*Integration.* $\int_{r<1}r^{-3}d^4p$ converges. The set $\lvert p_3\rvert<\theta<r<1$ contributes at most $C\int_\theta^1\frac\theta r\,r^{-4}r^3dr\le C$. The set $\lvert p_3\rvert>\theta$ is contained in $r>\theta$. So $\mathsf P_s(\theta)$ is $\int_{\theta<r<1}\frac{d^4p}{(2\pi)^4}$ of the first term of (16) up to $C'_j$. This equals $\log\frac1\theta$ times the integral over the sphere, which is $-\frac{11}{3\pi^2}$ by (19). $\square$

**Corollary 1.** Assume (J) with constants depending on the index $J_s$ of the level. Then

```math
\Bigl\lvert u_{g,s}+\frac{11}{3\pi^2}\log L_{s+1}\Bigr\rvert\le C'_{J_s}+C'_{J_{s+1}},\qquad
\Bigl\lvert\sum_{s=i}^{t-1}u_{g,s}+\frac{11}{3\pi^2}\log M_{i,t}\Bigr\rvert\le C'_{J_i}+C'_{J_t}. \tag{18}
```

*Proof.* Let $\mathsf h_s(\theta)=\mathsf P_s(\theta)+\frac{11}{3\pi^2}\log\frac1\theta$, so $\lvert\mathsf h_s\rvert\le C'_{J_s}$. By (11), $u_{g,s}+\frac{11}{3\pi^2}\log L_{s+1}=\lim_{\theta\to0}\lbrace\mathsf h_{s+1}(\theta)-\mathsf h_s(L_{s+1}\theta)\rbrace$. In the sum use $\theta_s=M_{s,t}\theta$ at level $s$. As $\theta_s=L_{s+1}\theta_{s+1}$, all terms except $\mathsf h_t(\theta)-\mathsf h_i(M_{i,t}\theta)$ cancel, before any absolute value is taken. $\square$

*Tori.* The $u_{g,s}$ are defined in infinite volume, so they do not depend on the period. On a torus of side $n_s$ the kernels are periodizations up to winding terms, and the difference of the scalar is $C'_je^{-c'_jn_s}$ per site. For $n_s\ge b_s^2$ this is a tail in the sense of ch05.

## 6. The coefficient

*Continuum operators.* At the background $B=\varepsilon X\cos(\tau x_0)e_1$, the Hessian of $\frac12\int\sum_{\mu<\nu}\lvert F_{\mu\nu}\rvert^2$ plus the gauge square $\lvert D\cdot a\rvert^2$ is $-D^2\delta_{\mu\nu}-2\operatorname{ad}F_{\mu\nu}$, and the ghost operator is $-D^2$. We diagonalize $\operatorname{ad}X=iq$, $q\in\lbrace0,2,-2\rbrace$, $\sum q^2=8=C_{\rm ad}$.

*Scalar part.* $-D^2=p^2+2q\varepsilon p_1\cos(\tau x_0)+q^2\varepsilon^2\cos^2(\tau x_0)$. By (15) the coefficient of $\varepsilon^2$ in the integrand of $\log\det(-D^2)$ is

```math
\frac{q^2}{2p^2}-\frac{q^2p_1^2}{p^2(p+\tau e_0)^2},\qquad\frac1{(p+\tau e_0)^2}=\frac1{p^2}-\frac{2p_0\tau}{p^4}+\tau^2\Bigl(\frac{4p_0^2}{p^6}-\frac1{p^4}\Bigr)+\dots
```

With the factor $4$ of (15) the response is $4q^2\omega_1^2(1-4\omega_0^2)r^{-4}$. The vector has four components and enters with $\frac12$, the ghost with $-1$. So the scalar part of $\mathcal I$ is $(\frac42-1)\cdot4C_{\rm ad}\,\omega_1^2(1-4\omega_0^2)r^{-4}$.

*Magnetic part.* $-2\operatorname{ad}F$ acts in the components $(0,1)$ with the eigenvalues $\pm2q\varepsilon\tau\sin(\tau x_0)$ up to a phase. There is no term of first order after the trace over the components. The second order is $-\frac12p^{-4}\cdot2\cdot4q^2\varepsilon^2\tau^2\cdot\frac12=-2q^2\varepsilon^2\tau^2p^{-4}$ in $\log\det$. With $\frac12$, the factor $4$ and the sum over $q$ the response is $-4C_{\rm ad}r^{-4}$.

The sum is the first term of (16). On the unit sphere of $\mathbb R^4$ the means are $\langle\omega_1^2\rangle=\frac14$, $\langle\omega_0^2\omega_1^2\rangle=\frac1{24}$, and the area is $2\pi^2$. Therefore

```math
\frac{2\pi^2}{(2\pi)^4}\,4C_{\rm ad}\Bigl(\frac14-\frac4{24}-1\Bigr)=\frac{32}{8\pi^2}\cdot\Bigl(-\frac{11}{12}\Bigr)=-\frac{11}{3\pi^2}. \tag{19}
```

*Comparison with the usual normalization.* $\beta\cdot\frac12\sum r_p^2$ with $r_p\approx\lvert F_{\mu\nu}\rvert$ is $\frac\beta2\int\sum_{\mu<\nu}\lvert F\rvert^2$. For $F=\frac{i}2F^a\sigma^a$, $\lvert F\rvert^2=\frac14(F^a)^2$, and the action is $\frac1{4g_0^2}\int(F^a_{\mu\nu})^2$ with $\frac1{2g_0^2}\sum_{\mu<\nu}(F^a)^2$. So $\beta=4/g_0^2$. The usual formula is $\frac{d}{d\log\Lambda}\frac1{g_0^2}=\frac{b_0}{8\pi^2}$ with $b_0=\frac{11}3C_A=\frac{22}3$. Then $\frac{d\beta}{d\log\Lambda}=\frac4{8\pi^2}\cdot\frac{22}3=\frac{11}{3\pi^2}$. This agrees, with the sign $\beta_s=\beta_{s+1}+u_{g,s}$: the coupling $\beta$ decreases towards coarse lattices.

## 7. The low orders of the logarithm

This section treats `ext:ch5-lowgauge`: no seeds, no gluino terms, no inherited correction $E,K$. $U$ is unflagged, all links are active. Notation of `expansion.md` §6.3: $a=\bar a+gZ$, $\mathsf F,\mathsf C$, $T=\sum T_X$, $\beta\approx y$, $g=y^{-1/2}$.

**Order counting.** Let a term of $T$ have degree $m\ge3$ in $(a,\mathsf b)$. The logarithm of the integral over $Z$ is a sum of connected graphs with $v$ vertices from $T$ and $E$ lines $\beta^{-1}\mathsf C$. Such a graph is proportional to $\beta^{\varrho}$, $\varrho=v-E$, and has degree $n=\sum m_i-2E$ in $\mathsf b$. So

```math
n-2\varrho=\sum_i(m_i-2)=:\mathrm{grade}\ \ge v. \tag{20}
```

On fields of size $t'$ it is at most $p\,y^{\varrho}t'^{\,n}=p\,(yt'^2)^{\varrho}t'^{\,\mathrm{grade}}$, i.e. $p\,g^{\mathrm{grade}}$. The terms of grade $\le2$ are: $\varrho=1$, $n=3,4$; $\varrho=0$, $n=1,2$; $\varrho=-1$, $n=0$. With the quadratic term $\varrho=1$, $n=2$ (grade zero) these are the degrees $2,\dots,2+2\varrho$ of the quoted statement; the term $\varrho=0,n=1$ vanishes by colour invariance.

*Order $\varrho=1$* (classical). The sum of the terms is $-\beta$ times the critical value of $\frac12\lVert\mathsf La+\mathsf f\rVert^2+T$, up to degree four: $\frac12\lVert\mathsf L\bar a+\mathsf f\rVert^2+T(\bar a)-\frac12\langle\partial T,\mathsf F^{-1}\partial T\rangle(\bar a)$. By (1) this is $\mathcal S_s$ up to degree four. What is needed is the local form of this statement:

**(C′)** The $c_X$ in hypothesis (C) satisfy

```math
\sum_Xc_X=-\sum_XT_X(\bar a,U)+\tfrac12\langle\partial T,\mathsf C\,\partial T\rangle(\bar a,U)+\sum_Xe_X(U),\qquad y\sup_x\sum_{X\ni x}e^{(A+3)n(X)}\lvert e_X\rvert\le p\,g^3, \tag{21}
```

with the same bound for the derivatives. (C′) implies (C), because the other terms are $p\,t^3$. It is a condition on the choice of the local terms $S_X$ of the action of level $s$. It holds by definition if the terms of degree 3 and 4 of $S_{\rm cl,s}$ are defined as the local terms of $T(\bar a)-\frac12\langle\partial T,\mathsf C\partial T\rangle$, and if the difference $\sum\kappa_r^\emptyset-\frac12\langle k,\mathsf H_sk\rangle$ is put into local form as in Lemma 4. One then has to prove the bounds of (J) and (A) for this choice, uniformly in $s$. **This is the classical recursion, which is left open here.**

*Order $\varrho=0$* (loop).

**Lemma 4 (local form).** Let $\mathsf n$ be an exponentially decaying, invariant matrix on plaquettes with $d_1^\dagger\mathsf nd_1=0$. Then $\mathsf n=\mathsf xd_2+d_2^\dagger\mathsf y$ with decaying $\mathsf x,\mathsf y$. Consequently, for $U$ with $r_P(U)\le t'$, $\sum\mathsf n(P,P')\langle k_P,\mathrm{Ad}(U(\gamma_{PP'}))k_{P'}\rangle$ is a sum of gauge invariant local terms that are at most $p\,t'^3$ in the norm (3.2) of `expansion.md`.

*Proof.* $d_1^\dagger\mathsf n$ vanishes on $d_1$, so $d_1^\dagger\mathsf n=\mathsf ad_2$ by Lemma 1. Then $d_0^\dagger\mathsf ad_2=0$, so $d_0^\dagger\mathsf a=\mathsf md_3$. The sum of $\mathsf m$ over its sites is a constant for the single orientation of 4-cells. It changes sign under a reflection, so it is zero after averaging. As in Lemma 2, $\mathsf m=d_0^\dagger\mathsf z$; replace $\mathsf a$ by $\mathsf a-\mathsf zd_3$, which does not change $\mathsf ad_2$. Now $d_0^\dagger\mathsf a=0$, so $\mathsf a=d_1^\dagger\mathsf x$ by Lemma 1 for columns. Then $d_1^\dagger(\mathsf n-\mathsf xd_2)=0$, and Lemma 1 for columns gives $\mathsf n-\mathsf xd_2=d_2^\dagger\mathsf y$. For the second claim: by the Bianchi identity the sum of the six transported $k_P$ of a 3-cell is a function of degree $\ge2$ in the curvatures. Changing a transport in a term with two curvatures costs a third curvature. The number of these is a power of the length. $\square$

(Without reflections there is one obstruction, the lattice form of $\int F\wedge F$.)

**Theorem 4.** Assume (J), (P), (F), (A), (C′). Let $S_{\rm loop,s}(U)=\sum\frac12\rho_s(P,P')\langle k_P,\mathrm{Ad}(U(\gamma_{PP'}))k_{P'}\rangle$ with $\rho_s$ from Theorem 1, and the same at level $s+1$, with $\lVert\rho_{s+1}\rVert\le C'_j$. On unflagged $U$ the logarithm of the step without seeds, gluino terms, $E$ and $K$ equals

```math
u'\text{-terms}-\beta S_{\rm cl,s}(U)-u_{g,s}S_{\rm cl,s}(U)-S_{\rm loop,s}(U)+\text{const}\cdot n_s^4+\sum_XR_X(U),\qquad\sup_x\sum_{X\ni x}e^{(A+1)n(X)}\lvert R_X\rvert\le p\,g^3, \tag{22}
```

and $\lvert\mathrm{const}\rvert\le C_Lg^2(1+b)^C$, after the extraction (6.6) of `expansion.md`. In the summed Taylor coefficients of degree $\le4$ at $\varrho=1$ and $\le2$ at $\varrho=0$ the error is $C_L(1+b)^Ce^{-c_Lb}$, multiplied by $\beta^\varrho$.

*Proof.* *Terms of grade $\ge3$.* By `expansion.md`, Theorem 7.4, terms with at least three small labels are at most $p\,g^3$ in the norm of (22). (A label $T_X$ of degree $m$ has size $p\,g^{m-2}$. Terms with two labels and grade $\ge3$, and Taylor remainders in one label, are of the same size by (20) and by the bounds on the derivatives in (A).) What remains are the terms of (20) with grade at most two, the linear and quadratic terms of (6.5), which are tails $p\,e^{-c_Lb}$, the determinant, the Haar density, and $S_{\rm loop,s+1}$ at $a=\bar a$.

*Power one* is (C′). *Power $-1$*: these terms have degree zero. They do not depend on $U$, are translation invariant, and their number per site is at most $C_L(1+b)^C$.

*Power zero.* Collect the terms of degree $\le2$:

```math
\begin{aligned}
\mathsf D_0(U)=&-\tfrac12\bigl(\log\det\mathsf F(U)-\log\det\mathsf F(1)\bigr)-\tfrac12\operatorname{Tr}\mathsf F^{-1}\partial^2T+\tfrac14\operatorname{Tr}(\mathsf F^{-1}\partial^2T)^2\\
&+\tfrac12\bigl\langle\partial T,\mathsf F^{-1}\partial\operatorname{Tr}(\mathsf F^{-1}\partial^2T)\bigr\rangle+\sum_e\log\hat\jmath(\bar a_e)-S_{\rm loop,s+1}(e^{\bar a}\bar V),
\end{aligned}\tag{23}
```

the derivatives of $T$ in $a$ at $\bar a$. We claim

```math
\mathsf D_0^{[\le2]}=-\bigl[W_s+\mathsf r_{s+1}\circ V_*\bigr]^{[\le2]} \tag{24}
```

up to the cut at distance $b$, which costs $C_L(1+b)^Ce^{-c_Lb}$. On a torus the integrals have finite dimension. The Laplace expansion of $\int e^{-\beta E_s(V,U)}dV$ over the slice, near $V_*$, does not depend on the chart. In the chart $e^aV_*$ the term of power zero is $-\frac12\log\det\mathsf F_s(U)$ plus a constant. In the chart $e^a\bar V$ insert $a=\bar a+\beta^{-1/2}B'$ and expand in the grade. The terms of power zero and degree $\le2$ are the first five of (23), with the signs given there. Finally $S_{\rm loop,s+1}(e^{\bar a}\bar V)$ has the quadratic part $\mathsf r_{s+1}(\mathsf A_0\mathsf b)$, since $e^{\bar a}\bar V=V_*$ to first order. The infinite-volume statement follows with an error $e^{-c'n_s}$.

By (5) the right side of (24) is $-u_{g,s}\mathcal S_s^{[2]}-\mathsf r_s$. All terms in (23) are sums, over a link $e$ (the index of the trace, or the first index of a scalar product), of functions of $U$ which decay exponentially away from $e$ and are invariant under coarse gauge transformations. In the axial gauge at $e$ such a function is analytic in the transported curvatures. The part of degree one vanishes by colour invariance. The part of degree two is $\frac12\sum D_e(P,P')\langle k_P,\mathrm{Ad}(U(\gamma_{PP'}))k_{P'}\rangle$ up to degree three. Let $\mathsf n=\sum_eD_e+u_{g,s}\mathsf H_s+\rho_s$, averaged over the symmetries, which does not change the sum of the quadratic parts as both sides are invariant. By (24) $d_1^\dagger\mathsf nd_1=0$ up to tails. By Lemma 4 the difference of the two sides as functions of $U$ is a sum of local terms of degree $\ge3$. On $\lvert\cdot\rvert\le t'$ these are $p\,t'^3\le p\,g^3$. In (22) $u_{g,s}S_{\rm cl,s}$ stands for its quadratic part; the rest is $p\,t^3$. $\square$

*Remarks.* 1. The slices are averaged in `expansion.md`. (23) holds for each slice, $\mathsf D_0^{[\le2]}$ is the same for all, and only the local form depends on the slice. 2. For complex $\beta$ in the domain (0.1) of `expansion.md` nothing changes.

## 8. Numerical checks (not part of the proof)

1. *Coefficient.* The angular means and (19) were computed symbolically; an independent calculation with heat-kernel coefficients ($-\frac1{12}$ for scalars, the magnetic term $+1$, $C_{\rm ad}=8$) gives the same $-\frac{11}{3\pi^2}$.
2. *Laplace expansion.* The combination of terms (23), and its classical analogue, was tested in a random one-dimensional integral with formal parameters: (24) holds exactly through degree two, the classical one through degree four.
3. *Identity (10).* Three-dimensional model, directions $0,1,3$, $L=3$, $\alpha=1$, block map with weight index one, Wilson action at the fine level, SU(2), exact joint Hessian. With wave number $\tau=2\pi/n_0$ the table shows the residual (right side of (10) minus left side) for fixed $p_3$. It vanishes like $\tau^2$; extrapolation from the last two entries gives $0.002$ ($p_3=1.5$). The separate terms are of order one: at $n_0=24$, $p_3=1.5$ they are $-0.818$, $-0.676$ and $-1.459$.

   | $n_0$ | 8 | 12 | 16 | 24 |
   |---|---|---|---|---|
   | residual, $p_3=1.5$ | 0.2445 | 0.1253 | 0.0743 | 0.0343 |
   | residual$/4\sin^2(\tau/2)$ | 0.417 | 0.468 | 0.488 | 0.503 |
   | residual, $p_3=2.6$ | 0.1587 | 0.0810 | 0.0480 | 0.0221 |

   (With index one the other aliases have amplitude $O(\tau)$ only. In this test the fine background is the exact stationary field, not a pure wave, so what is tested is (14).)
4. *Asymptotics.* For the four-dimensional Wilson action the charged part of $f_N(p_3)$ was computed on fibres (the neutral part has no pole). $p_3f_N(p_3)$ is $-1.357$, $-1.298$, $-1.242$ at $p_3=1,\frac12,\frac14$. A quadratic fit gives $-1.18$ at $p_3=0$; (16), (19) predict $-\frac{11}{3\pi}=-1.167$.

## 9. Points that a referee should check first

1. Hypothesis (J). It is the only input that is not proved, for levels below the first.
2. Lemma 3 and Step 3 of Theorem 2: $J\mathsf D$ is of first order in the gradient, which is $O(\varepsilon\tau^2)$ and *odd* in $\varepsilon$. A term $\varepsilon^2\tau^2$ in the gradient would destroy (10).
3. The limit $\kappa\to\infty$ and the Schur complement in (12), and $\delta'=0$ for $n=0$ in (13).
4. The order counting in Theorem 3, in particular that $\hat{\mathsf H}_s(0)=1$ for every orientation and that $T_3$ has order six.
5. In Theorem 1, the vanishing of the first moments of $\rho_{s+1}$, which gives $L^{-2}$ in place of $L^{-1}$, and the use of two differences of $\Psi_{\rm g}$ ($j\ge3$).
