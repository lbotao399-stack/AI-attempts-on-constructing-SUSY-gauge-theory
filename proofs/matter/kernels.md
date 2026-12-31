# Gluino kernels in a capped field: proof of hypothesis (G)

**Purpose.** `proofs/gauge/expansion.md` uses the gluino kernels in the form (G) of its §3. `filled-states.md`, Theorem 5.7, proves similar bounds in another form. This file compares the two line by line and proves (G) in the form in which it is used.

**Result.** (G) is a theorem (Theorems 3.1, 5.2 and Lemmas 2.2, 4.1, 4.2), if one reads "path" as "connected read set with a length" and if the graphs $C_s$ and scalars $I_s$ satisfy the bounds (S) of §1. (S) says nothing about the step. It is Theorem 7.1(i) of `filled-states.md`, which below the first levels depends on the open input (G2) there. With $C_s=I_s=0$ everything below holds without (S).

**Quoted facts.** (F1)–(F3) of `filled-states.md`, §5.1, and Proposition 4 (ranks) of `proofs/matter/filter.md`, where (F1)–(F3) are proved; Theorem 4.2 and Lemmas 4.4, 5.1, 5.2 of `filled-states.md`; the explicit free formulas of the article, Section 4; the index theorem of the article (`thm:index`, for periodic and antiperiodic signs). Nothing is taken from the manuscripts of November 2026.

## 0. Status table

"5.7" is Theorem 5.7 of `filled-states.md`.

| clause of (G) | in 5.7? | here |
|---|---|---|
| hypotheses: all plaquettes and all $\lVert U_{*,b}-W(\cdot)\rVert$ at most $\eta_L$ | the same, called $\delta$-good, $\delta=\eta_L$ | §1 |
| $A$ invertible, $\varLambda_z>0$ for real $z$ | yes | Theorem 3.1(i) |
| complex $z$, holomorphy | in (vi), for $\log\Lambda$ only, sketched | Theorem 3.1, all kernels |
| gauge invariant local terms of $\log\varLambda_z$ | yes, on balls | Theorem 3.1(iii), on thin sets |
| **sum over paths** with weight $e^{c'\lvert\pi\rvert}$ | **no**: terms read whole balls. This is not enough, see Remark 2.3 | Lemmas 2.1–2.5, Theorem 3.1(ii) |
| sum over the $\pi$ that meet a given site | no | Lemma 2.2(a) |
| $R+2$ link derivatives | yes | Theorem 3.1(ii), Lemma 6.1(b) |
| moments $C_jL^{-3/2}$, $C_jL^{5/2}$ of the ends | yes, without the weight $e^{c'\lvert\pi\rvert}$ | Theorem 3.1(iv), with the weight |
| value zero at the flat pair | for the sum. The use needs it **for each term** | Lemma 4.1 |
| covariance under reflections | for $\Lambda$, $\mathsf Y$ only | Lemma 4.2 |
| volume independence, antiperiodic tori, winding | asserted | Lemma 2.5 |
| $C_s,C_{s+1},I_s,I_{s+1}$ local, zero at the flat field | not a statement of 5.7 | Lemma 3.2, from (S) |
| item 2 | no | Theorem 5.2 |
| ranks congruent mod 4 (used in item 2) | no | Lemma 5.1, from `filter.md`, Proposition 4 |

Clauses that are weakened: see §6.3.

## 1. Setting

**Lattices.** One step $s+1\to s$, $L=L_{s+1}$, $j=J_{s+1}$. We first work on the infinite lattices. The coarse site $y$ sits at the vertex $Ly$ of $\mathbb Z^4$. Let $\mathfrak G$ be the graph with vertices $\mathbb Z^4$, the fine links (length $1$) and the coarse links (length $L$, joining $Ly$ and $L(y+\hat\mu)$). Distances $d$ are maximum distances in fine units.

**Capped pairs.** Let $0<\eta\le1$. $(W,U)$ is *capped* if all plaquettes satisfy $\lVert1-W_p\rVert,\lVert1-U_p\rVert\le\eta$ and every coarse link differs by at most $\eta$ from the product of $W$ along its straight path. This is the hypothesis of (G) with $\eta=\eta_L$, $U=U_*$. A field on a torus is regarded as a periodic field on the infinite lattice. It is capped there if it is capped on the torus.

**Data.** $P=P_{s+1}(W)$ and $P'=P_s(U)$ are the reference projections of `filled-states.md`, §5.3 ($H_{s+1}(W)$, $H_s(U_*)$ in (G)). $S=S_W$ is the column. For $z\in\mathbb C$ put

```math
A_{F,z}u=(u_+,e^{z/2}Su_-),\qquad A_{G,z}w=(e^{z/2}S^\dagger w_+,w_-),\qquad \mathsf A_z(u,w)=A_{F,z}Bu+A_{G,z}w\quad(u\in\operatorname{ran}P,\ w\in\ker P'),
```

$B=1+C$, $C=C_{s+1}(W)=(1-P)CP$, with values in $\mathfrak K=\mathfrak h_+\oplus\mathfrak h'_-$. For real $z$ this is (4.1), (4.3) of `filled-states.md` for the real column $e^{z/2}S$. We write $A_F=A_{F,0}$, $A_G=A_{G,0}$.

**Hypothesis (S) (graphs and scalars).** For $t\in\{s,s+1\}$, $C_t=(1-P_t)G_tP_t$, where $G_t=G_t^{(1)}+G_t^{(2)}$ is a sum of rows (7.1) of `filled-states.md` of degree one and two, and $I_t$ is a scalar of degree two as defined there. They are quaternionic, covariant, and have norms (7.2) at most $C'_j$ at a rate $c'_j>0$. $C'_j,c'_j$ depend on $j$ and on the ratios for the indices next to $j$, not on $s$, $N$ or the period.

*Status of (S).* It is part of Theorem 7.1(i) of `filled-states.md`. That theorem needs (G2) there. (G2) is known for the first level only. So (S) is proved for $s\ge N-1$ and conditional below. The matching conditions (7.4) of that file are not needed for (G). The choice $C_t=I_t=0$ satisfies (S) trivially.

**Constants.** $R_0=R+2$. $C_j$ depends on $j$ and the exponents, $C_L,c_L$ also on $L$ and on $C_j',c_j'$. $\eta_L$ is chosen last. Constants may change from line to line.

## 2. Path kernels

**Definition.** A *label* is a pair $\pi=(X,\ell)$, where $X$ is a finite connected subgraph of $\mathfrak G$ (a single vertex is allowed) and $\ell\ge0$ is an integer not smaller than the total length of the links of $X$. We write $\lvert\pi\rvert=\ell$. A *path kernel* is a family $K=(K_\pi)$. $K_\pi(x,y;W,U,z)$ is a matrix on spin and colour, it reads only links in $X$, it is zero unless $x,y$ are vertices of $X$, it has $R_0$ continuous derivatives in the links and is holomorphic in $\lvert z\rvert<\mathsf r$. Its *value* is $\sum_\pi K_\pi$. For a function $f$ of links and $z$ let

```math
\lvert f\rvert_\eta=\sum_{k\le R_0}\frac{\eta^k}{k!}\sup\lvert\partial_{\xi_1}\cdots\partial_{\xi_k}f\rvert ,\qquad
[\![K]\!]_a=\max\Bigl\{\sup_x\sum_y,\ \sup_y\sum_x\Bigr\}\sum_\pi e^{a\lvert\pi\rvert}\lvert K_\pi(x,y)\rvert_\eta ,
```

the first supremum over capped pairs, $\lvert z\rvert<\mathsf r$ and left invariant directions with $\lvert\xi_{i,e}\rvert\le1$. The product is

```math
(K_1K_2)_{(X,\ell)}(x,y)=\sum_{X_1\cup X_2=X,\ \ell_1+\ell_2=\ell}\ \sum_{v}K_{1,(X_1,\ell_1)}(x,v)\,K_{2,(X_2,\ell_2)}(v,y).
```

The vertex $v$ lies in $X_1$ and $X_2$, so $X$ is connected.

**Lemma 2.1.** The path kernels with $[\![\cdot]\!]_a<\infty$ form a Banach algebra with unit. The value map is a homomorphism into the bounded operators, with norm at most $[\![K]\!]_0$. If $[\![K]\!]_a\le\frac12$, then $(1+K)^{-1}$ exists in the algebra.

*Proof.* $\lvert fg\rvert_\eta\le\lvert f\rvert_\eta\lvert g\rvert_\eta$ by the Leibniz rule, and $e^{a\ell}$ is multiplicative. The unit is the identity on labels $(\{x\},0)$. The operator bound is Schur's test. The last claim is the geometric series. ∎

**Lemma 2.2.** (a) For $a'<a$ and every vertex $v$

```math
\sum_{\pi\ni v}\sum_{x,y}e^{a'\lvert\pi\rvert}\lvert K_\pi(x,y)\rvert_\eta\le C(1+(a-a')^{-4})[\![K]\!]_a .
```

(b) The projection of $X$ to the coarse lattice is covered by at most $C(1+\lvert\pi\rvert/(Lb))$ balls of radius $b$ with connected intersection graph.

*Proof.* (a) $X$ is connected and contains $v$ and $x$, so $\lvert\pi\rvert\ge d(x,v)$. Hence the sum is at most $\sum_xe^{-(a-a')d(x,v)}[\![K]\!]_a$. (b) A closed walk along a spanning tree of $X$ has length at most $2\lvert\pi\rvert$. Put centres on it at distances at most $Lb$, and use that coarse links are straight segments of length $L\le Lb$. ∎

**Remark 2.3 (why balls are not enough).** In Theorem 5.7 the term number $\rho$ reads the ball $B_\rho(x)$. A ball of coarse radius $\rho/L$ needs at least $c(\rho/Lb)^4$ balls of radius $b$. The norms of the expansion contain $e^{(A+3)n(X)}$ with the cover number $n(X)$. For $\rho/L\gg b^{4/3}$ this factor is larger than any $e^{a\rho}$ with fixed $a$. So Theorem 5.7 as stated does not give step 1 of Theorem 7.4 of `expansion.md`, which uses Lemma 2.2(b). The remedy is that the terms in its proof are products of transports. They *read* thin sets. Large balls occur only in the *estimate* of a difference of two transports, and there the cap holds everywhere by hypothesis.

**Lifts.** A flat kernel $K_0$ is a matrix $K_0(x,y)$, invariant under coarse translations, with $\lVert K_0\rVert_b=\max\{\sup_x\sum_y,\sup_y\sum_x\}e^{b\,d(x,y)}\lvert K_0(x,y)\rvert$. The path kernel $\mathcal V(K_0)$ has, for each of the $24$ orders of the axes, the term $\frac1{24}K_0(x,y)\otimes\mathrm{Ad}\,W(\sigma)$ with the coordinate path $\sigma$ from $y$ to $x$ and the label $(\sigma,\lvert\sigma\rvert)$, $\lvert\sigma\rvert\le4d(x,y)$. For kernels between coarse sites, $\mathcal V_U(K_0)$ is the same with coarse paths and $U$. $S_W$, $S_W^\dagger$ and the Wilson matrix $H(W)$ are lifts of their flat values (by the definition of the column, and because $H$ couples neighbours only).

**Lemma 2.4.** Let $a>0$, $b>8a$. $C$ depends on $a,b,R_0$, not on $\eta$.
(a) $[\![\mathcal V(K_0)]\!]_a\le C\lVert K_0\rVert_b$, also for $\mathcal V_U$.
(b) $[\![\mathcal V(K_1)\mathcal V(K_2)-\mathcal V(K_1K_2)]\!]_a\le C\eta\lVert K_1\rVert_b\lVert K_2\rVert_b$, if the difference is written with the labels below.
(c) $[\![\mathcal V_U(K_0)-\mathcal V(K_0)]\!]_a\le C_L\eta\lVert K_0\rVert_b$ for kernels between coarse sites.
(d) Let $K_0$ be Hermitian, $\lVert K_0\rVert_{b_0}\le c_1$, $f$ holomorphic near its spectrum, and $[\![K-\mathcal V(K_0)]\!]_{a_0}\le c_2\varepsilon$ with $\varepsilon\ge\eta$. There are $a,\varepsilon_*>0$, $C$, depending on $c_1,c_2,a_0,b_0,f$ and the distance of a contour from the spectrum, such that for $\varepsilon\le\varepsilon_*$ the contour integral $f(K)$ is a path kernel with $[\![f(K)-\mathcal V(f(K_0))]\!]_a\le C\varepsilon$.

*Proof.* (a) A transport over $\ell$ links has norm one, and $k$ derivatives in unit directions are at most $(2\ell)^k$. So $\lvert\cdot\rvert_\eta\le(1+2\ell)^{R_0}$, and $e^{4ad}(1+8d)^{R_0}\le Ce^{bd}$.

(b) A triple of paths $\sigma_1:v\to x$, $\sigma_2:y\to v$, $\sigma_3:y\to x$ gets the weight $24^{-3}$, the term $K_1(x,v)K_2(v,y)\otimes[\mathrm{Ad}W(\sigma_1\sigma_2)-\mathrm{Ad}W(\sigma_3)]$ and the label $(\sigma_1\cup\sigma_2\cup\sigma_3,\ \ell)$, $\ell=\sum\lvert\sigma_i\rvert\le8(d(x,v)+d(v,y))$. The sum over all triples is the difference in question, because $\sum_vK_1(x,v)K_2(v,y)=(K_1K_2)(x,y)$. The term reads three paths only. *Estimate:* $\sigma_1\sigma_2\sigma_3^{-1}$ is a closed path of length $\ell$ on $\mathbb Z^4$. Exchanges of neighbouring steps, at most $\ell^2$, and cancellations reduce it to the empty path. Each exchange changes the transport by a conjugate of a plaquette. All plaquettes of $\mathbb Z^4$ are at most $\eta$. So the bracket is at most $2\ell^2\eta$. Its derivatives of order $k\ge1$ carry $\eta^k\le\eta$. Hence $\lvert\cdot\rvert_\eta\le C\eta(1+\ell)^{R_0+2}$, and the polynomial is paid by $b-8a$.

(c) Replace the $n$ coarse links of a path one after the other by their straight fine paths. The term is the difference of the two transports, its label is the union of the two paths with length $2Ln$, and it is at most $2n\eta$ in value.

(d) For $\zeta$ on the contour $(\zeta-K_0)^{-1}$ is bounded. By the Combes–Thomas argument (conjugation with $e^{bd(\cdot,x_0)}$, $b$ small) it has $\lVert(\zeta-K_0)^{-1}\rVert_{b_1}\le C$ for some $b_1>0$, uniformly in $\zeta$. By (a), (b), $(\zeta-K)\mathcal V((\zeta-K_0)^{-1})=1+O(\varepsilon)$, and the same in the other order. By Lemma 2.1 $\zeta-K$ is invertible in the algebra with inverse $\mathcal V((\zeta-K_0)^{-1})+O(\varepsilon)$. Integrate against $f(\zeta)$. ∎

All these operations commute with gauge transformations: $K_\pi(x,y;W^g,U^g)=g_xK_\pi(x,y;W,U)g_y^{-1}$, with $g$ at $Ly$ for coarse sites. They commute with coarse translations and with rotations of the axes, which act on spin by a lift that commutes with $\Gamma$, because all averages run over all orders of the axes.

**Lemma 2.5 (tori).** Let $\Lambda=(\mathbb Z/n_s)^4$ and let $\epsilon_\mu=\pm1$ be any boundary signs. For a path kernel $K$, covariant under coarse translations, and a periodic capped pair let

```math
K^{\rm tor}(x,y)=\sum_{w\in\mathbb Z^4}\epsilon^w\,K(x,y+n_{s+1}w)\qquad(\text{fine units},\ \epsilon^w=\textstyle\prod\epsilon_\mu^{w_\mu}).
```

$K\mapsto K^{\rm tor}$ is a homomorphism. Each term has the projected read set and the same length, and all row, column and site-hit sums are at most those on the infinite lattice. Lifts go to the lifts of the periodized flat kernels with the boundary signs. So $P$, $P'$, $S$, $H$ of the torus are the images of those of the infinite lattice. A label with $2\lvert\pi\rvert<Ln_s$ has a read set in a ball that is embedded in the torus. In every other label $\lvert\pi\rvert\ge Ln_s/2$.

*Proof.* $K$ commutes with the translations by the period, by covariance and periodicity of the field. So it acts on functions that are periodic up to the signs, and $K^{\rm tor}$ is its matrix there. This gives the homomorphism property, also for inverses and contour integrals. The signs have modulus one. The other statements are clear. ∎

Consequently all bounds are independent of the volume and of the signs, and winding paths are included in the sums. It suffices to work on the infinite lattice.

## 3. The kernels of one step

**Theorem 3.1.** Let $a_0>0$. There are $\eta_L,g_L,\mathsf r,a_L>0$ and $C_L$, independent of $s$, $N$ and the period, such that the following holds for $\eta\le\eta_L$, capped pairs, $\lvert z\rvert<\mathsf r$, and every quaternionic path kernel $C=(1-P)CP$, covariant as in §2, with $[\![C]\!]_{a_0}\le g\le g_L$. Put $\varepsilon=\eta+g+\mathsf r$.

(i) On every torus $\mathsf A_z$ is invertible, and $\varLambda_z=\det\mathsf A_z>0$ for real $z$.

(ii) The following are path kernels, holomorphic in $z$, with $[\![\cdot]\!]_{a_L}\le C_L$: $P$, $P'$, $\mathsf M_z$, $1-\mathsf M_z$, the ends $\mathsf E_{h,z}$, $\mathsf E_{p,z}^\dagger$ and the graph $\mathsf G'_z$. They differ from the lifts of their free values by at most $C_L\varepsilon$, and the free value of $\mathsf G'$ is zero.

(iii) $\log\varLambda_z=\sum_\pi\varphi_\pi(W,U;z)$ with gauge invariant $\varphi_\pi$ that read only $\pi$, are holomorphic in $z$, and satisfy $\sum_{\pi\ni v}e^{a_L\lvert\pi\rvert}\lvert\varphi_\pi\rvert_\eta\le C_L$ for every $v$. In particular $\lvert\log\varLambda_0(1,1)\rvert\le C_Ln_s^4$.

(iv) Let $l=\lvert x/L-Y\rvert$ be the coarse distance and $c'=\min\{\kappa_j/16L,a_L/2\}$. After decreasing $\eta_L,g_L,\mathsf r$, both ends satisfy

```math
\sup_x\sum_Y\sum_\pi e^{c'\lvert\pi\rvert}(1+l)^{\mathsf P}\lvert\mathsf E_\pi(x,Y)\rvert\le C_jL^{-3/2},\qquad
\sup_Y\sum_x\sum_\pi e^{c'\lvert\pi\rvert}(1+l)^{\mathsf P}\lvert\mathsf E_\pi(x,Y)\rvert\le C_jL^{5/2}. \tag{3.1}
```

*Proof.* $O(\varepsilon)$ denotes path kernels of norm at most $C_L\varepsilon$ at some rate that depends on $L,a_0$ only and may decrease finitely often.

*Step 1: building blocks.* By (F2) the free projections have $\lVert\cdot\rVert_b\le C_j$ for some $b=b_j$, in the units of their lattice. Lemma 2.4(d) with the sign function gives $P=\mathcal V(P_{s+1})+O(\eta)$; for $s+1=N$ it is applied to $H(W)=\mathcal V(H_0)$, whose free value has a spectral gap. On the coarse lattice it gives $P'=\mathcal V_U(P_s)+O(\eta)$, and by Lemma 2.4(c) $P'=\mathcal V(P_s)+O(\eta)$. $S$ is a lift of finite range. So $A_{F,z}$, $A_{G,z}$ are lifts of $A_F$, $A_G$ at $W=1$ up to $O(\mathsf r)$, holomorphic in $z$. $B=1+O(g)$.

*Step 2: one Gram matrix for all $z$.* Let $\mathcal A_z=(A_{F,z}BP,\ A_{G,z}(1-P'))$ on $\mathfrak h\oplus\mathfrak h'$ and

```math
Z_z=\mathcal A_z\mathcal A_0^\dagger=A_{F,z}BPB^\dagger A_F^\dagger+A_{G,z}(1-P')A_G^\dagger . \tag{3.2}
```

The adjoint is taken at $z=0$, so $Z_z$ is holomorphic in $z$. By Lemma 2.4(b) $Z_z=\mathcal V(Z^{\rm free})+O(\varepsilon)$, $Z^{\rm free}=\mathsf A^{\rm free}\mathsf A^{{\rm free}\dagger}$. By Lemma 5.1 of `filled-states.md` $\lVert(\mathsf A^{\rm free})^{-1}\rVert\le C_jL$, and $\lVert A_F\rVert,\lVert A_G\rVert\le1$. So the spectrum of $Z^{\rm free}$ lies in $[c_jL^{-2},2]$. For small $\varepsilon$ Lemma 2.4(d) gives

```math
Z_z^{-1}=\mathcal V((Z^{\rm free})^{-1})+O(\varepsilon),\qquad \log Z_z=\mathcal V(\log Z^{\rm free})+O(\varepsilon), \tag{3.3}
```

with a contour in the right half plane. Let $\mathcal R=P\oplus(1-P')$ and $Z^\flat=\mathcal A_0^\dagger\mathcal A_0+1-\mathcal R$. Its free value is at least $c_jL^{-2}$ by the same lemma, so $Z^\flat$ is invertible too.

*Step 3: (i).* Pass to the torus by Lemma 2.5. $Z_z$ invertible implies that $\mathsf A_z$ is surjective. $Z^\flat$ invertible implies that $\mathsf A_0$ is injective. So the two spaces have equal dimension and $\mathsf A_z$ is invertible for all $\lvert z\rvert<\mathsf r$. For real $z$ the column $e^{z/2}S$ is real and spin-blind, so $\mathsf A_z$ is quaternionic and $\varLambda_z>0$ by Lemma 1.1(c) of `filled-states.md`.

*Step 4: (ii).* $\mathsf A_z\mathsf A_0^\dagger Z_z^{-1}=1$, hence $\mathsf A_z^{-1}=\mathsf A_0^\dagger Z_z^{-1}=(\mathsf K_z,\mathsf T_z)$ with

```math
\mathsf K_z=PB^\dagger A_F^\dagger Z_z^{-1},\quad \mathsf T_z=(1-P')A_G^\dagger Z_z^{-1},\quad
\mathsf M_z=B\mathsf K_zA_{F,z},\ \ \mathsf E_{h,z}=B\mathsf K_zA_{G,z}P',\ \ \mathsf E_{p,z}^\dagger=\mathsf T_zA_{F,z},\ \ \mathsf G'_z=-\mathsf T_zA_{G,z}P' . \tag{3.4}
```

For real $z$ these are the matrices of Theorem 4.2 of `filled-states.md` for the column $e^{z/2}S$, that is those of `block:det` and (`eq:block-ends`) of the article. For complex $z$ they are the holomorphic continuations. They are finite products of path kernels that are lifts up to $O(\varepsilon)$. Lemma 2.4(b) gives the claim. The free value of $\mathsf G'$ is zero by Lemma 5.1 there.

*Step 5: (iii).* On the torus $\det Z_z=\varLambda_z\varLambda_0$ in paired bases, and $\varLambda_0>0$. So

```math
\log\varLambda_z:=\operatorname{Tr}\log Z_z-\tfrac12\operatorname{Tr}\log Z_0 \tag{3.5}
```

satisfies $e^{\log\varLambda_z}=\varLambda_z$. It is real at $z=0$. For real $z$ its imaginary part is continuous and in $2\pi\mathbb Z$, hence zero. Let $\varphi_\pi$ be the sum of the traces over spin and colour of the entries $(x,x+n_{s+1}w)$, with sign $\epsilon^w$, of the term $\pi$ of the two kernels. A diagonal entry is transformed by conjugation, so $\varphi_\pi$ is gauge invariant. The bound is Lemma 2.2(a).

*Step 6: (iv).* The lift of the free end has the terms $\frac1{24}E_0(x,Y)\otimes\mathrm{Ad}W(\sigma)$ with $\lvert\sigma\rvert\le4Ll$. So $e^{c'\lvert\sigma\rvert}(1+l)^{\mathsf P}\le C_je^{\kappa_jl/2}$, and the sums of absolute values are at most those of (5.1) in `filled-states.md`: $C_jL^{-3/2}$ and $C_jL^{5/2}$. In the correction $l\le\lvert\pi\rvert/L$, so $(1+l)^{\mathsf P}e^{c'\lvert\pi\rvert}\le C_Le^{a_L\lvert\pi\rvert}$, and by (ii) the correction costs at most $C_L\varepsilon$. Choose $\varepsilon$ after $L$ such that this is at most $L^{-3/2}$. The constant $C_j$ is not affected. ∎

**Lemma 3.2 (graphs and scalars).** Assume (S). For $\eta\le1$ and $a=c'_j/8$ (in the units of level $t$) $G_t$ and $C_t$ are path kernels, $[\![C_t]\!]_{a'}\le C_LC_j'\eta$ for some $a'=a'(j,L)$, and $I_t=\sum_\pi I_{t,\pi}$ with gauge invariant terms and $\sum_{\pi\ni v}e^{a'\lvert\pi\rvert}\lvert I_{t,\pi}\rvert_\eta\le C_LC'_j\eta^2$. All terms of $G_t$ and $I_t$ vanish at the flat field.

*Proof.* Expand the averages in (7.1) of `filled-states.md`. A term has a coordinate path from $x$ to a corner of each $p_i$, the four links of $p_i$, and a coordinate path from $y$ to $x$. The union is connected and has length at most $4r+16$. The factor $f_{p_i}$ is at most $C\eta$ in value by the cap, and derivatives of order $k\ge1$ carry $\eta^k\le\eta$. So the term is at most $C\eta^k(1+r)^{C}\lvert c\rvert$ for degree $k$, and the polynomial is paid by $c'_j-4a$. For $C_t=(1-P_t)G_tP_t$ use Lemma 2.1 and the bound of $P_t$. The scalar is the same with one base point and two factors $f$. The $f_p$ vanish at the flat field. On a torus use Lemma 2.5, which is the evaluation on the periodic extension of Theorem 7.1(ii) there. ∎

So the hypothesis $[\![C_{s+1}]\!]\le g_L$ of Theorem 3.1 follows from the cap, by $C_LC_j'\eta_L\le g_L$.

## 4. Two additions to the expansion

**Lemma 4.1 (zeros of single terms).** The kernel $\mathsf N_z=\mathsf G'_z-C_s(U)$ of $D_z$ has an expansion as in Theorem 3.1(ii) in which every term vanishes at $W=1,U=1,z=0$. For the scalar $\log\varLambda_z-\log\varLambda_0(1,1)+I_s(U)-I_{s+1}(W)$ the same is achieved by subtracting from each $\varphi_\pi$ the number $\varphi_\pi(1,1;0)$.

*Proof.* The scalar is clear, since the $I_{t,\pi}$ vanish at the flat field and $\sum_\pi\varphi_\pi(1,1;0)=\log\varLambda_0(1,1)$, absolutely convergent on each torus. For the kernel let $K_\pi$ be the terms of $\mathsf N_z$ on the infinite lattice and $K^\flat_\pi(x,y)=K_\pi(x,y;1,1;0)$. By Lemma 5.1 of `filled-states.md` and Lemma 3.2, $\sum_\pi K_\pi^\flat(x,y)=0$ for each pair $x,y$ of the infinite lattice. Replace the term $\pi=(X,\ell)$ by the $24$ terms

```math
\tfrac1{24}\bigl[K_\pi(x,y;W,U;z)-K_\pi^\flat(x,y)\,\mathrm{Ad}\,W(\sigma)\bigr],\qquad \sigma\text{ a coordinate path from }y\text{ to }x,
```

with the label $(X\cup\sigma,2\ell)$. This is a label, because $X$ is connected and contains $x,y$, so $\lvert\sigma\rvert=\lvert x-y\rvert_1\le\ell$. The subtracted terms add up to $\mathcal V(\sum_\pi K^\flat_\pi)=0$. Each new term is covariant and vanishes at the flat pair. The norm at the rate $a_L/4$ is at most $C_L$. Project to the torus by Lemma 2.5. Winding terms then vanish at the flat pair as well, for any boundary signs. ∎

**Lemma 4.2 (reflections).** Mark by a tilde the matrices built with exchanged chiralities from $(1-P,-C^\dagger,1-P')$ and the wave factor $\bar z$. Then

```math
\widetilde{\mathsf M}=1-\mathsf M^\dagger,\qquad\widetilde{\mathsf E}_p=\mathsf E_h,\qquad\widetilde{\mathsf E}_h=\mathsf E_p,\qquad\widetilde{\mathsf G}'=-\mathsf G'^\dagger,\qquad\widetilde\varLambda_{\bar z}=\overline{\varLambda_z}.
```

Hence the expansions of Theorem 3.1 can be chosen covariant under all signed permutations of the axes.

*Proof.* Let $z$ be real; the general case follows by continuation. The statements on $\varLambda$ and $\mathsf G'$ are Lemma 4.4 of `filled-states.md`. From its proof we use: if $A_Fx=A_Gw$ and $\widetilde A_F\tilde x=\widetilde A_G\tilde w$, then $\langle\tilde x,x\rangle=\langle\tilde w,w\rangle$. Let $\mathcal N=B\operatorname{ran}P$. $\mathsf M$ is the projection onto $\mathcal N$ along $\{x:A_Fx\in A_G\ker P'\}$. $\widetilde{\mathsf M}$ is the projection onto $\mathcal N^\perp=(1-C^\dagger)\ker P$ along $\{\tilde x:\widetilde A_F\tilde x\in\widetilde A_G\operatorname{ran}P'\}$. The two kernels are orthogonal by the relation, with complementary dimensions. $1-\mathsf M^\dagger$ is the projection onto $(\operatorname{ran}\mathsf M)^\perp$ along $(\ker\mathsf M)^\perp$. So it is $\widetilde{\mathsf M}$.

For $w\in\operatorname{ran}P'$, $n=\mathsf E_hw$ is the vector of $\mathcal N$ with $A_Fn=A_G(w+w')$ for some $w'\in\ker P'$. For $x\in\mathfrak h$, $\tilde w=\widetilde{\mathsf E}_p^\dagger x$ is the vector of $\operatorname{ran}P'$ with $\widetilde A_F(x-\tilde n)=\widetilde A_G\tilde w$ for some $\tilde n\in\mathcal N^\perp$. So $\langle\mathsf E_hw,x\rangle=\langle n,x-\tilde n\rangle=\langle w+w',\tilde w\rangle=\langle w,\tilde w\rangle$. This is $\widetilde{\mathsf E}_p=\mathsf E_h$, and the last identity is the same with exchanged roles.

*Covariance.* Under rotations each term is covariant (§2). A reflection acts on spin by a matrix that anticommutes with $\Gamma$ and maps the data to the tilde data at the reflected fields. So the reflected family is an expansion of the same kernels. Take half the sum of the family and its reflection (the reflection of $\mathsf E_h$ is an expansion of $\mathsf E_p$, that of $\mathsf M$ one of $1-\mathsf M^\dagger$). Rotations form a normal subgroup, so the average is covariant under the full group. Bounds, zeros and (3.1) are preserved. ∎

On a torus the symmetries are those signed permutations that preserve the boundary signs.

## 5. Change of the reference state

**Lemma 5.1 (ranks).** There is $\eta'_j>0$ such that for every period, all boundary signs and every gauge field $U$ of level $s$ with plaquettes at most $\eta'_j$: $\operatorname{rank}P_s(U)=\operatorname{rank}\frac12(1+\operatorname{sgn}H(U))\equiv\operatorname{rank}P_+$ modulo $4$. Here $H$ is the Wilson matrix on the lattice of level $s$.

*Proof.* $\operatorname{rank}P_s(U)$ is the number of positive eigenvalues of $\mathcal V_U(2P_s-1)$ by definition ($s<N$). This number is that of $H(U)$ by Proposition 4 of `filter.md`: the two free symbols are joined by a path of Hermitian matrices with square one and with uniformly bounded derivatives in $p$, and the lifts stay invertible along the path. The boundary signs play no role in that argument, since it compares transports on the covering lattice. The congruence is the index theorem of the article, for $\eta'_j\le\varepsilon_*$. ∎

**Theorem 5.2 (item 2 of (G)).** Assume (S) and $\eta_L\le\eta'_{j}$, for the indices of both levels. Let $W',W''$ be fields of level $s+1$ on a torus with plaquettes at most $\eta_L$, equal outside a set $\mathsf S$ of links. Then there is $\mathsf Q=\sum_\Pi\mathsf Q_\Pi$ with $\mathsf Qv_{s+1}(W')=v_{s+1}(W'')$ and all properties listed in (G), item 2.

*Proof.* This is Lemma 5.2 of `expansion.md`. Its inputs are single-lattice statements, and they are proved now: $P(W)$, $C_{s+1}(W)$ are path kernels and $I_{s+1}(W)$ is a sum of path terms (Lemmas 2.4(d), 3.2, with the plaquette cap only), and the ranks are congruent (Lemma 5.1). We add the details on paths.

*Differences.* If $X$ contains no link of $\mathsf S$, then $K_\pi(W')=K_\pi(W'')$, because $K_\pi$ reads only $X$. So $\mathsf D(P_1)-\mathsf D(P_0)$, $d\Gamma(C'')-d\Gamma(C')$ and $I(W'')-I(W')$ are sums over labels that meet $\mathsf S$.

*Conjugation.* The commutator of $\theta\mathsf D(P_1)$ or $d\Gamma(C'')$ with the column of all letters $(a^\dagger,a)$ is a path kernel $\mathsf k$ on two copies of the index set, with $[\![\mathsf k]\!]_{a'}\le C_L$. By Lemma 2.1 $e^{\mathsf k}$ is a path kernel with $[\![e^{\mathsf k}]\!]_{a'}\le e^{C_L}$. A quadratic term with the label $(X_0,\ell_0)$ and letters at $x,y\in X_0$ becomes a sum of quadratic terms with labels $(X_1\cup X_0\cup X_2,\ell_1+\ell_0+\ell_2)$, where $X_1$ joins $x$ to the new position of the first letter and $X_2$ joins $y$ to that of the second. The union is connected and still meets $\mathsf S$. By Lemma 2.2(a) the sums over the labels through a site are at most $C_Lh^2$ at a smaller rate.

*Exponential.* (5.4), (5.5) of `expansion.md` give $\varepsilon_{\mathsf Q}(\pi)=e^{x_\pi}-1\le x_\pi e^{x_\pi}$ with $\sum_{\pi\ni v}x_\pi e^{c'\lvert\pi\rvert}\le C_Lh^2$, hence the bound $C_{L,h}$. The dressing and the scalar are treated as there. For derivatives: at most $R_0$ of the $k$ factors are differentiated, each at the cost $C_L$. The projection $\mathcal P_4$ may be applied to each $\mathsf Q_\Pi$, because it acts on words. ∎

**Corollary 5.3.** Under (S), hypothesis (G) of `expansion.md` holds in the reading of §6.3, with $\eta_L$, $c_L=\mathsf r/2$ and $c'$ that depend on the choices (1), (2) there and on the constants of (S). It holds on all tori and for all boundary signs. With $C_t=I_t=0$ it holds unconditionally, given the quoted facts.

## 6. How (G) is used

### 6.1 Sizes of the labels

**Lemma 6.1.** Let $f$ be an entry of a term of Lemma 4.1 (kernel or scalar), with label $\pi$, and let $\lVert f\rVert$ be its norm $\lvert f\rvert_{\eta_L}$ with $\lvert z\rvert<\mathsf r$.
(a) Suppose that in some gauge every link read by $f$ is $e^{a_e}$ with $\lvert a_e\rvert\le\varrho$, $4L\varrho\le\eta_L$. Then $\lvert f\rvert\le C_L(\varrho+\lvert z\rvert)\lVert f\rVert$ for $\lvert z\rvert\le\mathsf r/2$.
(b) Derivatives of order $k\le R_0$ in directions of size at most $\lambda$ on $X$ are at most $k!\,(\lambda/\eta_L)^k\lVert f\rVert$.

*Proof.* (b) is the definition of $\lvert\cdot\rvert_\eta$. (a) $\lvert f\rvert$ is gauge invariant. $f$ reads only $X$, so we may set all other links equal to $1$. For $0\le\theta\le1$ the pair with the links $e^{\theta a_e}$ on $X$ and $1$ elsewhere is capped: plaquettes are at most $4\varrho$ and the coarse links deviate by at most $(L+1)\varrho$. So $\lvert f(W,U;0)\rvert=\lvert\int_0^1\partial_\theta f\,d\theta\rvert\le(\varrho/\eta_L)\lVert f\rVert$. The dependence on $z$ is bounded by Cauchy's inequality. ∎

**Application to Theorem 7.4 of `expansion.md`, "Gluino paths".** Let first $\lvert\pi\rvert\le Lb$. Since $n_s\ge b^2$, $\pi$ does not wind around the torus. The fillings between a coordinate path and a link of $\pi$ lie within coarse distance $4b$ of $\pi$, inside the support, which is enlarged by $40b$. So in the axial gauge at a point of $\pi$ the protector gives $\varrho\le p\,t$, and Lemma 6.1 gives $p(g+\lvert z\rvert)e^{-c'\lvert\pi\rvert}$ after summation. Now let $\lvert\pi\rvert>Lb$. This includes all winding labels. Then $e^{-c'\lvert\pi\rvert}\le e^{-c'Lb/2}e^{-c'\lvert\pi\rvert/2}\le g\,e^{-c'\lvert\pi\rvert/2}$ by (0.2) there, and no smallness of the links is needed. The present text of the proof uses the axial gauge for all paths that do not wind. For $\lvert\pi\rvert\gg b$ the filling can leave the support, where only the cap is known. So the case distinction has to be at $\lvert\pi\rvert\sim b$ and not at winding. The result is the same.

### 6.2 The other places

* *Lemma 5.1 there* needs invertibility, holomorphy and $\mathsf G'=(1-P')\mathsf G'P'$, $\mathsf E_h=\mathsf E_hP'$, $\mathsf T=(1-P')\mathsf T$: (3.4).
* *(5.3) there* needs (3.1) for open letters and the bound $C_L$ for $\mathsf M,1-\mathsf M$: Theorem 3.1. For a letter $\mathrm{ev}_{V_*}(\psi_i)$ the projection $P_{s+1}(V_*)$ or its complement is composed with the end. Its row sums with moments are at most $C_j$, uniformly in $L$, by Lemma 2.4(d) on the fine lattice alone. So $C_jL^{-3/2}$ remains.
* *Second application of Lemma 5.1* (coarse letters): column $1$, $P=P'$, $B=1+C_s$. There $\mathsf M=\mathsf E_h=(1+C_s)P'$ and $\mathsf E_p^\dagger=1-P'-C_s$, path kernels by Lemma 3.2.
* *Lemma 6.1 there (multiplicativity)* needs that a term reads only its support. This holds by definition. The functions $K_\pi$ are defined on the restrictions of capped pairs to $X$. All pairs used there, $(W,U_*)$, the hybrid fields and $V_*^D$, are capped everywhere.
* *Corollary 7.6(iv)* needs $\lvert\log\varLambda_0(1,1)\rvert\le C_Ln_s^4$: Theorem 3.1(iii).
* *Theorem 9.1 there* uses a bounded extension of the terms of $P_N$ to fields without cap, from `overlap_occupied_rotation_dec24.md`, §2. This is not part of (G) and is not proved here.

### 6.3 Exact form of the clauses that were changed

1. *Path.* A path is a label $(X,\ell)$: a finite connected set of fine and coarse links with total length at most $\ell$. Used are only connectedness, Lemma 2.2, and that the term reads only $X$ and has its letters on $X$.
2. *Moments of the ends.* $C_jL^{-3/2}$ and $C_jL^{5/2}$ hold for the values. For derivatives we prove $C_L$ only. In the norms of `expansion.md` a derivative has a direction of size $t$ times a polynomial, so it costs $C_Lp\,t\to0$, and (5.3) there holds also with derivatives.
3. *Flat pair.* The vanishing is needed for each term, and the expansion must be chosen accordingly (Lemma 4.1).
4. *Lattice symmetries.* Those that preserve the boundary signs.
5. *Graphs and scalars.* The clauses on $C_s,C_{s+1},I_s,I_{s+1}$ are the hypothesis (S). It is an input about the definition of the reference states and not a property of the kernels. For §§5–7 of `expansion.md` every choice with (S) is admissible, also $C_t=I_t=0$. The matching conditions matter only where the size of the low orders is improved.

## 7. Open points

1. **(S) below level $N-1$.** Precise statement: for each $s<N-1$ there are rows $G_s$ and scalars $I_s$ of the form of §1 that satisfy the matching conditions (7.4) of `filled-states.md` with norms at most $C'_j$, uniformly in $s$ and $N$. This is Theorem 7.1 there. It depends on (G2) there, a uniform bound of the cubic part of the classical action. Without the matching conditions there is nothing to prove, since zero is admissible.
2. **Free filter.** (F1)–(F3) and Proposition 4 are quoted from `filter.md`. The uniformity in the level of $\kappa_j$, $C_j$ enters all constants here.
3. **Index theorem.** Lemma 5.1 uses $\nu\in4\mathbb Z$ from the article. We read its proof, which covers all boundary signs, but we did not re-prove it here.
4. **Extension beyond the cap** at the first level (last item of §6.2). It is outside (G).
5. **Rate.** The rate $c'$ in (3.1) depends on $L$. In coarse units $c'L$ is not bounded below uniformly in $L$ (we have $a_L$ from Neumann series only). `expansion.md` does not need more.

**Numerical check.** Random matrices ($\dim\mathfrak h=8$, $\dim\mathfrak h'=4$, random graph, $z=0$, $0.3$, $0.2+0.4i$): the inverse formula (3.4) with the adjoint at $z=0$, and the identities of Lemma 4.2 for $\mathsf M,\mathsf E_h,\mathsf E_p,\mathsf G'$, hold with errors below $2\cdot10^{-14}$. This tests the algebra only, not the estimates.

## 8. Points that a referee should check first

1. **Remark 2.3 and Lemma 2.4(b).** The terms read three thin paths, but the estimate uses plaquettes of the filling, which the term does not read. This is legitimate only because the cap holds everywhere, and because $\lvert\cdot\rvert_\eta$ is a supremum over globally capped pairs.
2. **Step 2 of Theorem 3.1.** $Z_z=\mathcal A_z\mathcal A_0^\dagger$ is not Hermitian for $z\ne0$. Lemma 2.4(d) needs only that the flat comparison kernel is Hermitian. Check (3.5), in particular the branch.
3. **Order of the constants in (3.1).** $C_j$ must not depend on $L$. The factor $C_L\varepsilon$ is made small by $\eta_L$, $g_L$, $\mathsf r$, all chosen after $L$. $\eta_L$ also depends on the constants of (S).
4. **Lemma 4.1.** The sum of the flat values vanishes for each pair $x,y$ of the *infinite* lattice, not only after periodization. This is what makes the winding terms vanish at the flat pair for all signs.
5. **Theorem 5.2.** The labels after conjugation: connected, still meeting $\mathsf S$, and summable through a given site.
6. **Lemma 4.2.** The exchange $\mathsf E_h\leftrightarrow\mathsf E_p$ under reflections, and the average over rotations and one reflection.
