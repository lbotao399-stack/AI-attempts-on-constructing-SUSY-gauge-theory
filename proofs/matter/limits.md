# Trajectory, partition function, auxiliary time, local fields and filled tori

This document belongs to the lattice construction of N = 1 SU(2) super Yang–Mills theory. The project notes
`n1/research/overlap_adjoint_20261205/overlap_*.md` cite an outside manuscript for some estimates about the trajectory of
couplings, the partition function, the comparison with an auxiliary time, and local fields. This document replaces those
citations. Section 10 lists every citation and the place where its statement is proved now. Section 11 lists what is still open.

## 0. Conventions and inputs

### 0.1 Results

| here | statement | used in the article for |
|---|---|---|
| Lemma 1.1, 1.2 | a schedule with all required properties exists; scale inequalities | `sec:vacuum-schedule` |
| Theorem 2.1 | all couplings at once | `thm:trajectory` |
| Theorem 3.6, Corollaries 3.7, 3.8 | lower bound of the partition function for infinitely many periods, on the growing schedule | `prop:target`, `thm:lower`, `eq:vacuum-moment` |
| Propositions 4.1–4.5 | heat evolution: positivity, exact form, locality, starting data | `prop:limits-comp`, `lem:limits-two` |
| Theorem 5.1 | one insertion in one step | `prop:fields-linear` |
| Theorems 6.2, 6.3 | the basis of local fields, its inverse, change of the starting level | `thm:columns` |
| Theorems 7.2, 7.4 | terms that join several insertions | $\mathcal N_s$ in `thm:products` |
| Theorem 8.3, Corollary 8.4 | the two flows | `lem:limits-two` |
| Theorem 9.1 | words in all cells of a torus | `lem:limits-filled` |

Everything is derived from the inputs (I1)–(I7) of 0.4. These are statements about one integration step or about the
Gaussian theory. They are not proved here.

### 0.2 Scales

Levels $s=0,\dots,N$ run from coarse to fine. The step $s+1\to s$ has the odd ratio $L=L_{s+1}$ and the index $j=J_{s+1}$. $M_{i,t}=a_i/a_t=\prod_{i\lt l\le t}L_l$. Put
$\ell_0=\frac{11}{3\pi^2}$ and

```math
x_s=x+\ell_0\log M_{0,s},\quad b_s=\lceil(\log x_s)^2\rceil,\quad S_s=e^{(\log\log x_s)^2},\quad t_s=x_s^{-1/2}S_s,\quad w_s=x_{s+1}^{-1/2}t_s .
```

For $s=N$ the number $x_{N+1}$ is that of the continued schedule. The torus of level $s$ has side $n_s$ and $V_s=n_s^4$ sites.
On a step we write $y=x_{s+1}$, $g=y^{-1/2}$, $S=S_{s+1}$, $t=t_{s+1}=gS$, $t'=t_s$, $b=b_{s+1}$, $h=h_{s+1}$, and

```math
D=J_s,\qquad P=D-2,\qquad R=D+1 .
```

So $D\ge6$, $P\ge4$, $R\ge7$, and $j\in\lbrace D,D+1\rbrace$. $C$ is absolute. $C_j$ depends on the index $j$ and its neighbours, on finite lists of orders
and exponents, and not on any ratio. $C'_j,c'_j>0$ may also depend on ratios and slot weights. A *scale polynomial* is a quantity
$0\le p\le C'_j(1+b+S)^{C'_j}$. We write $p$ or $p_s$ for scale polynomials. They may change from line to line, finitely often.

### 0.3 Arrays and norms

A *slot* is a creating or removing letter with a site, a spin and a colour index. The density of level $s$ is

```math
\mathcal A_s(U)=e^{u_s-\beta_sS_{{\rm cl},s}(U)-S_{{\rm loop},s}(U)}\ \mathrm{ev}_U\bigl[e^{E_s(U)}\mathcal P(K_s)(U)\bigr]v_s(U). \tag{0.1}
```

$v_s(U)=e^{-I_s(U)}\bigwedge(1+C_s(U))\Psi_{P_s(U)}$ is the filled state with its stationary graph and scalar. $\mathrm{ev}_U$ projects creating slots to $\ker P_s(U)$ and
removing slots to $\operatorname{ran}P_s(U)$. After the projection all letters anticommute. $\mathcal P(K)$ is the sum over families of terms $K_{X,\mathcal F}$
with disjoint supports whose sets $\mathcal F$ exhaust the flagged sites. A *flagged* site is a corner of a plaquette with $\lVert1-U_p\rVert\gt t_s$.

$n(X)=n_{b_s}(X)$ is the least number of balls of radius $b_s$ with connected intersection graph that cover $X$, and $\mathsf v=(2b_s+1)^4$. Then
$\mathrm{diam}X\le(2b_s+1)n(X)$, $|X|\le\mathsf v\,n(X)$, and $n(X\cup Y)\le n(X)+n(Y)$ if $X\cap Y\ne\emptyset$.

An *array* $G$ is a family of even or odd exterior polynomials with supports. For a regular coefficient $F$ with anchor $o$ let $|F|_o$ be the largest value of
$|\partial_{\xi_1}\cdots\partial_{\xi_k}F|$ over $k\le J_s+1$, over fields without flagged site in the support, and over directions with

```math
|\xi_e|\le t_s(1+d(o,e))^{J_s-2} .  \tag{0.2}
```

The anchored norm with exponent $A$ is

```math
\lVert G\rVert_A=\sup_o\sum_{X}e^{A\,n(X)}\sum_Ih_s^{|I|}(1+d_o(I))^{J_s-2}|G_{X,I}|_o ,  \tag{0.3}
```

where $d_o(I)$ is the largest distance of a slot from $o$. For exceptional terms the supremum of the modulus replaces $|\cdot|_o$, and the sum is over all terms at the root $o$. The *hit norm* is the
same expression with the sum over all terms whose support contains a given site. Since $n(X)\ge d(o,o')/(2b_s+1)$ for $o,o'\in X$,

```math
\lVert G\rVert^{\rm hit}_{A-1}\le C(1+b_s)^4\lVert G\rVert_A . \tag{0.4}
```

An *insertion* $G^u$ is an array all of whose terms have the same root $u$, which lies in every support. Its norm is (0.3) without the supremum.
An insertion is multiplied by a parameter $\sigma$ with $\sigma^2=0$, of the parity of $G$, so that $\sigma G$ is even.

### 0.4 Inputs

**(I1) Interpolation of the gauge field.** `proofs/gauge/linear-flow.md`, Theorem 2. There is a linear map $\mathsf A$ from coarse to fine link potentials, commuting with coarse
translations, with

```math
\lVert\nabla^i\mathsf A(e,b')\rVert\le C_jL^{-1-i}e^{-\kappa_jd(e,b')},\qquad0\le i\le j-1, \tag{0.5}
```

$d$ in coarse units. Its alias amplitudes $\mathsf m_l(p)$, defined by $(\mathsf Ab)(q_l)=L^4\mathsf m_l(p)b(p)$, $q_l=(p+2\pi l)/L$, are analytic near the real cube. $\mathsf m_l(p)=O(|p|^j)$ for $l\ne0$, and
$\mathsf m_0(p)=L^{-1}(1+O(p))$, with derivatives of $L\mathsf m_0$ at $0$ bounded by $C_j$.

**(I2) Response of the fine field.** `proofs/gauge/expansion.md`, 4.2–4.5, and `proofs/gauge/predictor.md`, Theorem B. Let a fine root $o$ have the parent $o'$ and let $U=e^{t'\mathsf y}$ be in the axial gauge at $o'$. There is a gauge
transformation of the fine field, trivial at $o$, after which the fine links on a support $X\ni o$ are $V_e=e^{ta_e}$ with

```math
a=\tfrac{t'}t\mathsf A\mathsf y+\mathsf e,\qquad|\mathsf e|\le(1+n(X))^{C}\bigl\lbrace p\,(t+e^{-c'_jb})(1+|Z|)^C+C'_j(1+b)^{C'_j}S^{-1}(1+|Z|)\bigr\rbrace, \tag{0.6}
```

where $Z$ is the normalized Gaussian fluctuation and $|Z_e|\le c'_jS$ on the domain of integration. First derivatives of $a$ in a coarse direction (0.2) are $\frac{t'}t\mathsf A$ applied to the direction divided by
$t'$, with an error as in (0.6). Derivatives of order $2,\dots,R$ satisfy the bound of $\mathsf e$. All this is in the norm

```math
|a|_{\rm dir}=\sup_e|a_e|(1+d(o,e))^{-P} \tag{0.7}
```

with $d$ in fine units. On the domain of integration all plaquettes read by $X$ are at most $\frac12t$, also for $V=e^{t\theta a}$, $0\le\theta\le1$.
(The last addition: such a plaquette has the logarithm $\theta t\,d_1a+O(pt^2)$, and $t|d_1a|$ is at most the plaquette bound at $\theta=1$ plus $pt^2$.)

**(I3) Free gluino.** `proofs/matter/filter.md`, Theorems 1–3; article, Lemma `lem:gauss-ends` and Proposition `prop:filter`. The projection $P_s(p)$ is analytic in a strip of width $\kappa_j$, and its kernel decays exponentially. For real $p\ne0$ its range is the graph
$\lbrace u+\mathsf X_s(p)u:\gamma_5u=u\rbrace$ with $\lVert\mathsf X_s(p)\rVert\le C_j/|p|$ for $|p_\mu|\le\pi$, and $P_s(0)=\frac12(1-\gamma_5)$. An unpaired fine slot $i$ is replaced by $\sum_Y\mathsf E(i,Y)\Psi_Y$. The *open ends* satisfy
$\mathsf E_-=P_{s+1}\mathsf E_-P_s$, $\mathsf E_+=(1-P_{s+1})\mathsf E_+(1-P_s)$ at $U=V=1$, and for $0\le i\le j-2$

```math
\sup_x\sum_Ye^{\kappa_j|x/L-Y|}\lVert\nabla^i\mathsf E(x,Y)\rVert\le C_jL^{-\frac32-i},\qquad\sup_Y\sum_xe^{\kappa_j|x/L-Y|}\lVert\nabla^i\mathsf E(x,Y)\rVert\le C_jL^{\frac52-i} . \tag{0.8}
```

In alias form $\mathsf E$ is analytic near $p=0$. The aliases $l\ne0$ vanish at $p=0$ to order $j-1$, and the alias $l=0$ maps the band at $p=0$ identically to itself with the factor $L^{-3/2}$ in position space.
(From `eq:gauss-ends`: $t_l$ contains $j-1$ factors that vanish at $p=0$ for $l\ne0$. For $l=0$ the identity $|t_0|^2\mathsf X(q_0)z_+=z_--\sum_{l\neq0}|t_l|^2\mathsf X(q_l)z_+$ gives $t_0\mathsf X(q_0)z_+=z_-/\bar t_0$ at $p=0$, with $t_0=L^{-1/2}$; the cell transform contributes $L^{-2}$, and
$L^{-2}L^{1/2}=L^{-3/2}$.) In a field with small plaquettes the first bounds hold for $i=0$, and changing the links from $1$, or differentiating, costs $C'_jt$ times a power of the length. A pair of slots gives a number $\mathsf Q(i,i')$ with $\sup_i\sum_{i'}|\mathsf Q(i,i')|\le\varkappa_L$.

**(I4) Cluster form of one step.** `proofs/gauge/expansion.md`, §§1, 6, 7. The integrand is a normalized local law times a product of factors $1+f_\ell$ with labels $\ell$, supports $X_\ell$ and values in the even part of the slot algebra. Lemmas 1.1–1.7 there hold in any commutative Banach algebra. Without a correction from
the previous level, and with derivatives and slots included, the labels have

```math
B:=\sup_x\sum_{\ell:x\in X_\ell}\varepsilon(\ell)e^{(A+1)n(X_\ell)}\le p\,g ,  \tag{0.9}
```

labels that contain a seed (a large plaquette or a large coordinate $|Z_e|\ge c'_jS$) have $B_{\rm seed}\le C'_je^{-c'_jS^2}$, and the change of the wave factor from $0$ to $z$, $|z|\le g$, costs $p|z|$. An inherited term of cover number $n$ with
$d$ slots and attached kernels of total length $l$ gets the output cover number

```math
n'\le C_j(1+n/L)+C_jd+C_jl/b . \tag{0.10}
```

**(I5) One step for the density.** Article, Theorem `thm:onestep` and section 6. For trial couplings with $|\beta_l-c_l|\lt3r_l$ the step maps corrections with $\lVert E\rVert,\lVert K\rVert\le16w_{s+1}$ and short zeros to such corrections of size at most $w_s/1000$ with the short
zeros of the next step, $\beta_s=\beta_{s+1}+u_{g,s}+u_{f,s}-\Delta_s$, $|\Delta_s|\le d_s:=(\log x_s)^{1/100}/S_s$, $h^2|z_s|\le C_jw_s/L$, and $|u_s-u_{s+1}|\le C'_j(1+\log x_{s+1})V_s$. All output is holomorphic in the trial couplings and real for real ones. The wave
factor is the only solution of its equation in a disk $|z|\le\varrho_s$, it satisfies $|z_s|\le\frac3{32}\varrho_s$, and the radii of two consecutive levels differ by a factor in $[\frac12,2]$.

*Normalization* (`prop:wavefit`, `prop:couplingfit`). The output satisfies $W^\chi(E_s)=0$ and $G_{q_{g,s}}(E_s)=0$. These two readings are sums over **all** supports, winding ones included, and their momenta depend on the index $J_s$ only. So $z_s$ and $\beta_s$ are functions of the total density of the level near $U=1$. They do not depend on how it is divided into terms, nor on the
numbers $b_s$, $t_s$ and the notion of a short support, which depend on $x_s$. Only the division of $\Delta_s$ into $d_{\rm loc}$ and $d_q$ does.

**(I6) Change of the reference state.** `overlap_occupied_rotation_dec24.md` §§1–4, `overlap_occupied_regions_dec24.md` §§1–2, and `proofs/matter/filled-states.md`. If two gauge fields $W',W''$ with small plaquettes differ only on links in a set $\mathcal S$, then
$\Psi_{P(W'')}=\mathsf Q\Psi_{P(W')}$, where $\mathsf Q$ is a sum of ordered words attached to paths that meet $\mathcal S$. After reduction to distinct slots the absolute sum of its coefficients, with weight $h$ per letter and an exponential weight in the lengths, is at most $e^{C'_j|\mathcal S|}$.
The same holds if further quadratic factors $e^{D}$, $D=\sum_YD_Y$ with exponentially summable kernels, are placed between the changes, as long as each $Y$ meets $\mathcal S$.

**(I7) First density.** `proofs/gauge/expansion.md`, Theorem 9.1, or `overlap_occupied_startup_dec24.md`. At level $N$ the overlap theory has the form (0.1) with $\beta_N=\beta_{\rm bare}+2\kappa$, $\lVert E_N\rVert\le x_N^{-1}S_N^{K_0}$, $\lVert K_N\rVert\le C'_je^{-c'_jS_N^2}$. Here the constant $K_0$ depends on $J_N$ only.

---

## 1. The schedule

### Lemma 1.1 (all choices can be made)

For every index $j\ge J_0$ let the following be given:

* a number $\Lambda(j)$, which depends on constants $C_{j-1},C_j,C_{j+1}$ only;
* for given ratios $L(J_0),\dots,L(j+1)$, a number $\eta(j)$;
* for given ratios and weights with index at most $j+1$, numbers $\mathsf X(j)$ and $\mathsf r(j)$.

There are powers of three $L(j)=3^{k(j)}\ge\Lambda(j)$ with $k(j)\mid k(j+1)$, a nondecreasing sequence $h(j)\ge\eta(j)$, a sequence $J_0=J_1\le J_2\le\dots$ with increments $0$ or $1$ and $J_s\to\infty$, and slot weights $h_s$, such that with $L_s=L(J_s)$, for all $x\ge\mathsf X(J_0)$:

(a) $x_s\ge\mathsf X(j)$ at each level $s$ with $J_s=j$, and also at the level before the first of them;

(b) every plateau $\lbrace s:J_s=j\rbrace$ is longer than $\mathsf r(j)$, and may be prolonged by any number of steps;

(c) $h_s\ge h(J_s)$ and $1\le h_{s+1}/h_s\le2$.

The schedule does not depend on $N$. A larger cutoff adds levels at the fine end.

*Proof.* The numbers $\Lambda(j)$ do not refer to ratios. Choose $k(J_0),k(J_0+1),\dots$ successively, each a large multiple of the previous one. Then choose $h(J_0),h(J_0+1),\dots$. Now all $\mathsf X(j),\mathsf r(j)$ are numbers. Construct the plateaus in the order of $j$. Since $\log L_s\ge\log3$, each step raises $x_s$ by at least $\ell_0\log3$. So after finitely many steps of
plateau $j$ one has $x_s\ge\mathsf X(j+1)$, the length exceeds $\mathsf r(j)$, and there is room for $\lceil\log_2(h(j+1)/h(j))\rceil$ further steps, on which $h_s$ is raised from $h(j)$ to $h(j+1)$ by factors in $[1,2]$. Then start plateau $j+1$. No choice for a plateau refers to a later one, except through the numbers fixed before the construction, and none refers to $N$. ∎

*Recovery after a change of the index.* Quantities that are computed from the fine end by $B_s\le\frac14B_{s+1}+C_j$ on plateau $j$ satisfy $B_s\le4^{-r}B_{\rm in}+\frac43C_j$ after $r$ steps, where $B_{\rm in}$ is the value at the first (finest) level of the plateau. So $B_s\le2C_j$ after $\mathsf r(j)=\log_4(B_{\rm in}/C_j)+2$ steps, and $B_s\le B_{\rm in}+2C_j$ before. Here $B_{\rm in}$ is bounded by a function of the constants with index $j+1$. If this is part of the list for
$\mathsf r(j)$ and $\mathsf X(j)$, the bounds at the coarse end of a plateau do not depend on the history.

### Lemma 1.2 (scales)

Let all constants $C'_j$, $1/c'_j$, $L(j),h(j)$ at levels with $J_s=j$ be at most $(1+\log\log x_s)^{1/10}$, by (a) of Lemma 1.1. For $x$ large and all $s$:

(i) $p_s\le e^{(1+\log\log x_s)^3}$, $C'_j(1+b_{s+1})^{C'_j}\le S_s^{1/10}$, $p_sx_s^{-\epsilon}\le x_s^{-\epsilon/2}$ for $\epsilon$ in a given finite list, and $p_sx_s^{C'_j}(e^{-c'_jb_s}+e^{-c'_jS_s^2})\le e^{-(\log x_s)^{3/2}}$.

(ii) $b_s\le b_{s+1}\le2b_s$, $b_{s+1}^2\le3b_s^2$, $\frac12\le w_{s+1}/w_s\le1$ and $t_{s+1}\le t_s\le2t_{s+1}$. If $n_s\ge b_s^2$, then $n_{s+1}\ge b_{s+1}^2$.

(iii) Let $Z(v)=1+\log v$, $r_s=x_sZ(x_s)^{-30}$, $\ell_s=x_{s+1}-x_s$. Then $400\,d_sZ(x_{s+1})^{32}\le\ell_s$, and

```math
4d_s\le r_{s+1}-r_s,\qquad\frac{400\,d_s}{r_{s+1}}\le\frac1{Z(x_s)}-\frac1{Z(x_{s+1})} . \tag{1.1}
```

(iv) For every $\eta\gt0$ there is $C_\eta$ with $p_s+L_{s+1}+b_s+S_{s+1}\le C_\eta M_{0,s}^\eta$ for all $s$. In particular $b_sa_s\le C\,a_0M_{0,s}^{-19/20}$. The constants may depend on $x$, not on $N$ or the period.

*Proof.* Put $\lambda=\log\log x_s$. Since $\ell_s=\ell_0\log L_{s+1}\le\ell_0\log(2+\lambda)$, $x_{s+1}/x_s\to1$ for $x\to\infty$, uniformly in $s$. So one may replace $s+1$ by $s$ at the cost of factors close to one.

(i) $\log S_s=\lambda^2$ and $\log b_s\le2\lambda+1$. So $\log p_s\le\log C'_j+3C'_j(1+\lambda)^2\le(1+\lambda)^3$ for large $\lambda$, and $\log(C'_j(1+b)^{C'_j})\le4(1+\lambda)^{11/10}\le\lambda^2/10$. The third bound follows from $(1+\lambda)^3\le\frac\epsilon2e^\lambda$. For the last one, $c'_j\min(b_s,S_s^2)\ge(1+\lambda)^{-1/10}(\log x_s)^2$ if $\lambda\ge1$, and the logarithm of the prefactor is at most $2(1+\lambda)^{1/10}\log x_s$.

(ii) follows from $x_{s+1}/x_s\to1$ and from the fact that $v^{-1/2}e^{(\log\log v)^2}$ has the logarithmic derivative $v^{-1}(-\frac12+2\log\log v/\log v)\lt0$ for large $v$. The last claim uses $n_{s+1}\ge3n_s$.

(iii) $d_sZ(x_{s+1})^{32}\to0$ uniformly, and $\ell_s\ge\ell_0\log3$. Next $(vZ^{-30})'=Z^{-30}(1-30/Z)\ge\frac12Z^{-30}$, so $r_{s+1}-r_s\ge\frac12\ell_sZ(x_{s+1})^{-30}\ge200\,d_s$. Further $(-1/Z)'=1/(vZ^2)$, so the right side of the second inequality is at least $\ell_sx_{s+1}^{-1}Z(x_{s+1})^{-2}\ge400\,d_sZ(x_{s+1})^{30}/x_{s+1}=400\,d_s/r_{s+1}$.

(iv) By (i) each of these quantities is at most $e^{(1+\lambda)^3}\le C_\eta x_s^{\eta'}$ for any $\eta'>0$, and $x_s\leq x+\ell_0\log M_{0,s}$ is at most a constant times any positive power of $M_{0,s}$. ∎

---

## 2. All couplings at once

### Theorem 2.1

Let $x$ be large, $c_0=x$, and let $c_s$ $(0\le s\le N)$ be real numbers. For $0\le s\lt N$ let $\Delta_s(\beta_{s+1},\dots,\beta_N)$ be holomorphic on the set $|\beta_l-c_l|\lt3r_l$ $(s\lt l\le N)$, with $|\Delta_s|\le d_s$ there, and real for real arguments. Let $\delta\in\mathbb C$, $|\delta|\le\frac18r_0$. The equations

```math
\beta_0=x+\delta,\qquad\beta_{s+1}-\beta_s=c_{s+1}-c_s+\Delta_s(\beta_{s+1},\dots,\beta_N)\quad(0\le s\lt N) \tag{2.1}
```

have exactly one solution with $|\beta_s-c_s|\le r_s$ for all $s$. It is holomorphic in $\delta$, real for real $\delta$, and

```math
|\beta_s-c_s-\delta|\le\tfrac14(r_s-r_0),\qquad\bigl\lVert\beta(\delta_2)-\beta(\delta_1)-(\delta_2-\delta_1)(1,\dots,1)\bigr\rVert_\infty\le\tfrac1{399}|\delta_2-\delta_1| . \tag{2.2}
```

All statements are uniform in $N$ and in the numbers $c_s$, $s\geq 1$.

*Proof.* Summation of (2.1) gives the equivalent fixed point equation $\beta=\Phi_\delta(\beta)$ with $\Phi_\delta(\beta)_s=c_s+\delta+\sum_{i\lt s}\Delta_i(\beta)$. Let $\mathcal B$ be the closed set $|\beta_s-c_s|\le r_s$. By (1.1), $\sum_{i\lt s}|\Delta_i|\le\frac14(r_s-r_0)$ on $\mathcal B$. So $|\Phi_\delta(\beta)_s-c_s|\le\frac18r_0+\frac14(r_s-r_0)\le r_s$, and $\Phi_\delta$ maps $\mathcal B$ into itself.

Take $\beta\in\mathcal B$ and $\xi$ with $\lVert\xi\rVert_\infty=1$. $\Delta_i$ contains only $\beta_l$ with $l\ge i+1$. For $|\zeta|\lt r_{i+1}\le r_l$ the point $\beta+\zeta\xi$ satisfies $|\beta_l+\zeta\xi_l-c_l|\lt2r_l$. By Cauchy's estimate the derivative of $\zeta\mapsto\Delta_i(\beta+\zeta\xi)$ at $0$ is at most $d_i/r_{i+1}$. $\mathcal B$ is convex. So the Lipschitz constant of $\Phi_\delta$ on $\mathcal B$ in the maximum norm is
at most $\sum_id_i/r_{i+1}\le\frac1{400}\sum_i(Z(x_i)^{-1}-Z(x_{i+1})^{-1})\le\frac1{400}$, by (1.1). Banach's theorem gives existence and uniqueness. The iterates starting from $c$ are holomorphic in $\delta$, real for real $\delta$, and converge uniformly.

For two values of $\delta$ the difference is $(\delta_2-\delta_1)(1,\dots,1)$ plus a vector of norm at most $\frac1{400}\lVert\beta(\delta_2)-\beta(\delta_1)\rVert$. So $\lVert\beta(\delta_2)-\beta(\delta_1)\rVert\le\frac{400}{399}|\delta_2-\delta_1|$, and (2.2) follows. ∎

**Use.** By (I5) the hypotheses hold with $c_{s+1}-c_s=-(u_{g,s}+u_{f,s})$. The step keeps trial couplings that need not be the output of the previous step. The equations (2.1) are the condition that the steps are consecutive integrals of one density. In particular $\beta_{\rm bare}=\beta_N-2\kappa$ satisfies $\frac{398}{399}\le d\beta_{\rm bare}/d\delta\le\frac{400}{399}$.

**One-loop sums.** The notes also need that $|\sum_{s\le i\lt s+m}u_{g,i}+\ell_0\log M_{s,s+m}|$ is bounded uniformly in $m$, and not only the bound for each single step. This is a statement about the gauge determinant. It belongs to `proofs/gauge/loop.md` and is not proved here, see Section 11.

---

## 3. Lower bound of the partition function

Let $\mathcal S=\mathcal S^{(0)}$ be a schedule as in Lemma 1.1, with any growth of the index, and let $L=L(J_0)=3^k$. For an integer $m\ge0$ let $\mathcal S^{(m)}$ be the schedule with $m$ more steps of index $J_0$ at the **coarse** end:

```math
J^{(m)}_s=J_0,\ h^{(m)}_s=h_0\quad(0\le s\lt m),\qquad J^{(m)}_s=J_{s-m},\ h^{(m)}_s=h_{s-m}\quad(s\ge m).
```

The reference $x$ belongs to the lowest level of each of them, $x^{(m)}_0=x$. So $x^{(m)}_s=x_{s-m}+m\ell_0\log L\ge x_{s-m}$ for $s\ge m$. The conditions (a)–(c) of Lemma 1.1 are lower bounds on $x_s$ and on the lengths of the plateaus, and conditions on $h_s$ and $J_s$ alone. They hold for $\mathcal S$, so they hold for every $\mathcal S^{(m)}$ with the same numbers $\mathsf X(j),\mathsf r(j)$. The bounds $C'_j\le(1+\log\log x_s)^{1/10}$ of Lemma 1.2 also become weaker when $x_s$ grows. Hence Lemma 1.2, Theorem 2.1 and the inputs (I1)–(I7) hold for all $\mathcal S^{(m)}$ **with constants that do not depend on $m$**. By construction

```math
J^{(m+1)}_{s+1}=J^{(m)}_s,\qquad L^{(m+1)}_{s+1}=L^{(m)}_s\quad(s\ge1),\qquad L^{(m+1)}_1=L,\qquad x^{(m+1)}_{s+1}=x^{(m)}_s+\ell_0\log L . \tag{3.0}
```

The theory of the article is $m=0$. The other schedules are used to compare tori of different size.

Periods are numbered by $i\ge0$. The torus $i$ has the side $n_s=3^in_0M^{(m)}_{0,s}$ at level $s$, where $n_0=32\cdot3^{j_0}$ is the least number of this form with $n_0\ge b_0^2$. So $n_0\le C(\log x)^4$. We write $V=V_0(i)=(3^in_0)^4$. Let

```math
\varrho=\tfrac18r_0,\qquad\delta=\varrho z,\quad|z|\lt1,\qquad D^{(m)}_{i,N}(z)=e^{-u_0}\mathcal Z ,
```

where $\mathcal Z$ is the partition function of the schedule $\mathcal S^{(m)}$ with $N$ steps at the bare coupling given by Theorem 2.1, and $u_0$ is the extracted number at level $0$. $D^{(m)}_{i,N}$ is holomorphic in $z$.

The lower bound cannot be read off from the expansion if $V$ is large, since the reference overlap between the filled state and the boundary state is small and the error is only bounded by $e^{CV}$. The proof has three parts. Small tori are treated directly. A large torus is compared with a smaller one that has one more level. This gives a good point $z$ for every torus, which may depend on the torus. Finally one point is found that is good for infinitely many tori.

### Lemma 3.1 (upper bound and sign)

There is $M\lt\infty$, independent of $i$, $N$ and $m$, with $|D^{(m)}_{i,N}(z)|\le e^{MV}$ for $|z|\lt1$. For real $z$ and at almost every field $U$ of level $0$ the number $e^{-u_0}\langle\Omega_+,\mathcal A_0(U)\rangle$ is nonnegative, and $D^{(m)}_{i,N}(z)$ is its integral over $U$.

*Proof.* $\mathcal Z=\int\langle\Omega_+,\mathcal A_0(U)\rangle dU$, because each block kernel has integral one and $\langle\Omega_+,\cdot\rangle$ is preserved by the block map of the gluino. In (0.1) at $s=0$ all operators have norm at most one after projection. The classical action is nonnegative, and its product with $\beta_0$ has real part at least $-C(1+x)V$. The loop row, the stationary scalar and the graph have bounded row sums, so the norm of $v_0(U)$ is at most $e^{CV}$. The regular exponent costs at most $\lVert E_0\rVert V$. For the exceptional part drop the condition that supports
are disjoint: $\sum\prod|K|\le\prod(1+|K|)\le e^{\lVert K_0\rVert V}$. This gives $M=C(1+x)$.

For the sign fix the coarse links $U$ and undo the integrations over the finer gluino variables. $\langle\Omega_+,\cdot\rangle$ passes through all block maps. What remains is an integral over the finer links of the bare gauge weight, the nonnegative normalized block kernels, and the Pfaffian of the massless overlap operator. The Pfaffian is nonnegative (article, section 2). ∎

### Lemma 3.2 (small tori)

There is $A_0\lt\infty$, which depends on $x$ and the fixed choices, with $D^{(m)}_{i,N}(z)\ge e^{-A_0V}$ for $0\le i\lt k$, $N\ge1$, $m\ge0$ and real $|z|\lt1$.

*Proof.* Now $n:=3^in_0\le C(\log x)^4$ and $V\le C(\log x)^{16}$, with $C$ depending on $L=L(J_0)$. Only data of level $0$ enter below. Their index is $J_0$, and their constants do not depend on $m$ and $N$. By Lemma 3.1 we may restrict the integral to the set $\mathcal U$ of fields with $\lVert U_e-1\rVert\le x^{-1}$ on all links. On $\mathcal U$ all plaquettes are good, so $\mathcal P(K_0)=1$.

*The free overlap.* Let $\Pi=P_0(U=1)$ and let $\mathsf X$ be the graph of (I3), so $\operatorname{ran}\Pi(p)=\lbrace u+\mathsf X(p)u\rbrace$. Every momentum on the antiperiodic torus has $|p|\ge2\pi/n$. The singular values of $\frac{1+\gamma_5}2:\operatorname{ran}\Pi(p)\to\lbrace\gamma_5=1\rbrace$ are at least
$(1+\lVert\mathsf X(p)\rVert^2)^{-1/2}\ge c|p|\ge c'/n$. There are $4\cdot3\cdot V/2=6V$ of them. Let $\mathsf k=1+\mathsf X$ be the inverse map from the plus space to $\operatorname{ran}\Pi$, so $\lVert\mathsf k\rVert\le Cn$.

*Column bound.* For a unit vector $\mathbf e$ at one site

```math
\lVert\mathsf X\tfrac{1+\gamma_5}2\mathbf e\rVert^2+\lVert\mathsf X^\dagger\tfrac{1-\gamma_5}2\mathbf e\rVert^2\le\frac C{n^4}\sum_p\frac1{|p|^2}\le C_{\ast} , \tag{3.1}
```

with $C_{\ast}$ independent of $n$: at most $C(nr)^4$ momenta satisfy $r\le|p|\lt2r$, and they contribute at most $Cr^2$. (Here the dimension four is used.) Since $\Pi$ and $1-\Pi$ act at fixed $p$ with norm one, the same bound holds for $\mathsf X\frac{1+\gamma_5}2(1-\Pi)\mathbf e$ and $\mathsf X^\dagger\frac{1-\gamma_5}2\Pi\mathbf e$.

*Fields in $\mathcal U$.* The kernel of $P_0(U)$ has summable link derivatives, so $\lVert P_0(U)-\Pi\rVert\le C'/x$. Then $\frac{1+\gamma_5}2P_0(U)\mathsf k=1+O(n/x)$ on the plus space. So the inverse of $\frac{1+\gamma_5}2$ on $\operatorname{ran}P_0(U)$ is $\mathsf k_U=P_0(U)\mathsf k(1+O(n/x))$, its norm is at most $2Cn$, and $\lVert\mathsf X_U-\mathsf X\rVert\le C'n^2/x$.
All singular values are at least $c'/(2n)$. Hence $|\langle\Omega_+,\Psi_{P_0(U)}\rangle|\ge(c'/2n)^{6V}$, and (3.1) holds for $\mathsf X_U$ and $P_0(U)$ with $2C_{\ast}$, since $n^2/x\to0$.

*Interaction.* We have $\Psi_{P_0(U)}=\langle\Omega_+,\Psi_{P_0(U)}\rangle\,e^{\mathcal X}\Omega_+$ with $\mathcal X=a^\dagger\mathsf X_Ua$. From $[\mathcal X,a^\dagger(v)]=a^\dagger(\mathsf X_Uv)$ and $[\mathcal X,a(v)]=-a(\mathsf X_U^\dagger v)$ we get

```math
e^{-\mathcal X}a^\dagger(v)e^{\mathcal X}=a^\dagger(v-\mathsf X_Uv),\qquad e^{-\mathcal X}a(v)e^{\mathcal X}=a(v+\mathsf X_U^\dagger v) .
```

($\mathsf X_U$ is extended by zero to the minus space.) Moreover $\mathcal X^\dagger\Omega_+=0$, because the minus space is empty in $\Omega_+$. So for every operator $\mathsf O$

```math
\langle\Omega_+,\mathsf O\Psi_{P_0(U)}\rangle=\langle\Omega_+,\Psi_{P_0(U)}\rangle\ \langle\Omega_+,e^{-\mathcal X}\mathsf Oe^{\mathcal X}\Omega_+\rangle .
```

For a projected letter at a site the conjugated letter is $a^\dagger$ or $a$ of a vector of norm at most $1+\sqrt{2C_{\ast}}=:c_X$, by (3.1). This number depends on $j$ only. Slot weights are chosen with $h\ge c_X$. Hence the conjugated exponent, including $-I_0(U)$ and the number-preserving graph $C_0(U)$, which vanish at $U=1$, has operator norm at most $V(w_0/1000+C'/x)$. Therefore

```math
\Bigl|\frac{e^{-u_0+\beta_0S_{{\rm cl},0}+S_{{\rm loop},0}}\langle\Omega_+,\mathcal A_0(U)\rangle}{\langle\Omega_+,\Psi_{P_0(U)}\rangle}-1\Bigr|\le e^{V(w_0/1000+C'/x)}-1\le\tfrac12 , \tag{3.2}
```

for large $x$, because $w_0\le S_0/x$ and $V\le C(\log x)^{16}$.

*Conclusion.* On $\mathcal U$ the gauge factor is at least $e^{-CV}$. The integrand is nonnegative by Lemma 3.1, so it equals its modulus, and by (3.2) it is at least $\frac12e^{-CV}(c'/2n)^{6V}$. The Haar measure of $\lbrace\lVert U-1\rVert\le x^{-1}\rbrace$ is at least $c_1x^{-3}$. So $D^{(m)}_{i,N}(z)\ge\frac12e^{-CV}(c'/2n)^{6V}(c_1x^{-3})^{4V}$. ∎

### Lemma 3.3 (one level more on a smaller torus)

There is $\eta\lt\infty$ such that for $i\ge k$, $N\ge1$, $m\ge0$ and real $|z'|\le\frac18$ there is a real $|z|\le\frac14$ with

```math
D^{(m)}_{i,N}(z)\ge e^{-\eta V}D^{(m+1)}_{i-k,N+1}(z'),\qquad V=V_0(i) .
```

*Proof.* By (3.0) the torus $i$ of $\mathcal S^{(m)}$ at level $s$ and the torus $i-k$ of $\mathcal S^{(m+1)}$ at level $s+1$ are the same lattice, since $3^in_0M^{(m)}_{0,s}=3^{i-k}n_0\,L\,M^{(m)}_{0,s}=3^{i-k}n_0M^{(m+1)}_{0,s+1}$. Call $(m,i,N)$ the first and $(m+1,i-k,N+1)$ the second history. Data of the second one carry a prime. The step $s+1\to s$ of the first and the step $s+2\to s+1$ of the second have the same index and ratio, also where the index changes. They act on the same lattices with the same stationary data and test momenta (these depend on the indices only). The kernel of the block map contains the coupling of the finer level. It is the same in both histories once these couplings agree, which the following induction shows level by level. They differ only in the reference values $x_s$ and $x'_{s+1}=x_s+\ell_0\log L$, which enter the radii and thresholds. The one-loop increments satisfy $m'_{s+1}=m_s$, $m=u_g+u_f$. So $c'_{s+1}=c_s-m'_0$.

*The second trajectory is one of the first history.* Let $\beta'$ be the trajectory at $z'$. We claim that $(\beta'_{s+1})_{0\le s\le N}$ solves the equations of the first history. Start at the bare end with the same density. Suppose that the densities agree on the lattice of level $s+1$ of the first history. Near $U=1$ all indicators are one and there is no exceptional part. So the total density determines the sum of the regular terms there. The couplings of level $s+1$ agree, so the block kernels of the step agree, and so does the integrated density for each trial value of the wave factor. By (I5), *Normalization*, the equations for the wave factor and for the coupling are readings of this density near $U=1$.
Hence the wave factors of both descriptions solve the same equation. By (I5) each one lies within $\frac3{32}$ of its own radius, and the radii differ at most by a factor two. So each solution lies in the disk of the other description, and by uniqueness they agree. Then the couplings agree, and so do the densities of the next level.

*It lies in the right domain.* The function $v(1+\log v)^{-30}$ has a derivative in $[0,1]$ for large $v$, so $r'_{s+1}\le r_s+\ell_0\log L$. By (2.2) for the second history,

```math
|\beta'_{s+1}-c_s|\le|\beta'_{s+1}-c'_{s+1}|+|m'_0|\le\tfrac18r_0+\tfrac14(r_s+\ell_0\log L-r_0)+|m'_0|\le r_s
```

for large $x$, since $\ell_0\log L$ and $m'_0$ are bounded: the first step of the second history has the index $J_0$ and the ratio $L$. By uniqueness in Theorem 2.1 it is the trajectory of the first history with $\varrho z=\beta'_1-x$. Since $\beta'_1=\beta'_0-m'_0+\Delta'_0$, we get $|z|\le|z'|+(|m'_0|+d_0)/\varrho\le\frac14$ for large $x$.

*The numbers.* The bare theories agree, so $\mathcal Z$ is the same. At $U=1$ the density of the common lattice is $e^{u_0+E_0(1)_\emptyset}$ times common factors in one description and $e^{u'_1+E'_1(1)_\emptyset}$ in the other, where $\emptyset$ denotes the part without slots. So $|u_0-u'_1|\le\frac1{1000}(w_0+w'_1)V$. By (I5) $|u'_1-u'_0|\le C'(1+\log x'_1)L^{-4}V$, with $C'$ belonging to $J_0$. Hence $D^{(m)}_{i,N}(z)=e^{u'_0-u_0}D^{(m+1)}_{i-k,N+1}(z')\ge e^{-\eta V}D^{(m+1)}_{i-k,N+1}(z')$, and $\eta$ does not depend on $m$. ∎

### Lemma 3.4 (three lines)

Let $F$ be holomorphic for $|z|\lt1$, $|F|\le e^{MV}$, and $|F|\le e^{-AV}$ on $[-\frac18,\frac18]$, with $M+A\ge0$. Then $|F|\le\exp\lbrace(M-\theta(M+A))V\rbrace$ on $[-\frac14,\frac14]$, with $\theta=1-\frac{\log4}{\log7}\gt0.28$.

*Proof.* Put $f(\zeta)=F(\frac{e^\zeta+e^{-\zeta}}{16})$ on the strip $0\le\mathrm{Re}\,\zeta\le\log7$. The argument has modulus at most $\frac{7+1/7}{16}\lt\frac12$. On $\mathrm{Re}\,\zeta=0$ it is $\frac18\cos\mathrm{Im}\,\zeta\in[-\frac18,\frac18]$. By the three lines theorem $|f(\zeta)|\le e^{-AV(1-\tau)+MV\tau}$ with $\tau=\mathrm{Re}\,\zeta/\log7$. For $0\le\mathrm{Re}\,\zeta\le\log4$ and $\mathrm{Im}\,\zeta\in\pi\mathbb Z$
the real arguments $\pm\frac18\cosh\mathrm{Re}\,\zeta$ cover $\frac18\le|z|\le\frac{17}{64}$, and $\frac{17}{64}\gt\frac14$. There $\tau\le1-\theta$, and $-A(1-\tau)+M\tau=M-(M+A)(1-\tau)\le M-\theta(M+A)$. ∎

### Proposition 3.5 (a good point for every torus)

There is $A\lt\infty$, independent of $i$, $N$ and $m$, with $\max_{-1/8\le z\le1/8}D^{(m)}_{i,N}(z)\ge e^{-AV_0(i)}$ for all $i\ge0$, $N\ge1$, $m\ge0$.

*Proof.* Since $\theta\gt0.28\gt L^{-4}$ there is $A\ge A_0$ with $\theta(M+A)\gt M+\eta+AL^{-4}$. We use induction on $i$ in steps of $k$, for all $N$ and $m$ at once. For $i\lt k$ use Lemma 3.2. Let $i\ge k$ and let $z'$ be a maximizing point for $(m+1,i-k,N+1)$, whose volume is $L^{-4}V$. By Lemma 3.3 there is $|z|\le\frac14$ with $D^{(m)}_{i,N}(z)\ge e^{-(\eta+AL^{-4})V}$.
If the claim were false for $(m,i,N)$, Lemma 3.4 would give $D^{(m)}_{i,N}(z)\le e^{(M-\theta(M+A))V}\lt e^{-(\eta+AL^{-4})V}$, a contradiction. ∎

### Theorem 3.6 (one point for infinitely many tori)

There is a sequence $N_1\lt N_2\lt\dots$ with the following properties.

(a) For all $m,i\ge0$ the functions $D^{(m)}_{i,N_q+m}$ converge for $q\to\infty$, locally uniformly in the unit disk, to a function $D^{(m)}_i$ that does not vanish identically.

(b) For almost every $z\in(0,\frac18)$ there are $C_{\ast}\lt\infty$ and infinitely many periods $i$ with

```math
D^{(0)}_{i,N_q}(z)\ge e^{-C_{\ast}V_0(i)}\qquad\text{for all }q\ge q(i). \tag{3.3}
```

For each of the other periods the same holds with a constant that depends on the period.

*Proof.* By Lemma 3.1 and Montel's theorem, and a diagonal choice over the countably many pairs $(m,i)$, there is one sequence $N_q$ with the convergence in (a). Write $D_i$ for one of the limits $D^{(m)}_i$. Then $|D_i|\le e^{MV}$, $D_i\ge0$ on the real interval, and by Proposition 3.5 there is a real $z_i$, $|z_i|\le\frac18$, with $D_i(z_i)\ge e^{-AV}$. This proves (a). We show, with $V=V_0(i)$,

```math
\int_0^{1/8}\Bigl(M-\frac{\log D_i(z)}V\Bigr)dz\le\tfrac54(M+A) . \tag{3.4}
```

Let $a$ run over the zeros of $D_i$ with $|a-z_i|\le\frac12$, with multiplicity, and let $q$ be their number. Put $r=\frac34$ and

```math
B_a(z)=\frac{r(z-a)}{r^2-\overline{(a-z_i)}(z-z_i)} .
```

$|B_a|=1$ on the circle $|z-z_i|=r$, which lies in the unit disk. So $F=D_i/\prod_aB_a$ is holomorphic with $|F|\le e^{MV}$ on $|z-z_i|\le r$. Since $|B_a(z_i)|=|a-z_i|/r\le\frac23$,

```math
q\log\tfrac32+\bigl(MV-\log|F(z_i)|\bigr)\le MV-\log D_i(z_i)\le(M+A)V . \tag{3.5}
```

$MV-\log|F|$ is harmonic and nonnegative on $|z-z_i|\lt\frac12$. By Harnack's inequality it is at most three times its value at $z_i$ on $|z-z_i|\le\frac14$, which contains $(0,\frac18)$. For real $z$ in this interval, $|r^2-\overline{(a-z_i)}(z-z_i)|\le\frac9{16}+\frac18$, so $|B_a(z)|^{-1}\le\frac{11}{12}|z-a|^{-1}\le|z-\mathrm{Re}\,a|^{-1}$. Hence

```math
\int_0^{1/8}\log\frac1{|B_a(z)|}dz\le\int_{-1/16}^{1/16}\log\frac1{|v|}dv=\tfrac18(1+\log16)\lt\tfrac12 .
```

So $V$ times the left side of (3.4) is at most $\frac38(MV-\log|F(z_i)|)+\frac q2$, and by (3.5) at most $\max(\frac38,\frac1{2\log(3/2)})(M+A)V\le\frac54(M+A)V$.

(b) Take $m=0$. The integrands in (3.4) are nonnegative and the bound does not depend on $i$. By Fatou's lemma $\liminf_{i\to\infty}(M-V_0(i)^{-1}\log D_i(z))\lt\infty$ for almost every $z\in(0,\frac18)$. For such $z$ there are $H\lt\infty$ and infinitely many $i$ with $D_i(z)\ge e^{(M-H)V_0(i)}$. By convergence $D_{i,N_q}(z)\ge\frac12e^{(M-H)V_0(i)}$ for $q\ge q(i)$. Take $C_{\ast}=|M-H|+\log2$.
For the last claim remove the countably many zeros of all $D_i$ in $(0,\frac18)$. ∎

### Corollary 3.7 (every level)

In the situation of (3.3), at every level $s$ of $\mathcal S$

```math
-\frac{\log(e^{-u_s}\mathcal Z)}{V_s}\le C_s:=C_{\ast}M_{0,s}^{-4}+\sum_{0\le r\lt s}C'_{(r)}(1+\log x_{r+1})M_{r,s}^{-4}, \tag{3.6}
```

where $C'_{(r)}$ is the constant of (I5) for the step $r+1\to r$. $C_s$ does not depend on the period and on $N$.

*Proof.* The left side is $V_s^{-1}(-\log D_{i,N}(z)+u_s-u_0)$. By (I5) $|u_{r+1}-u_r|\le C'_{(r)}(1+\log x_{r+1})V_r$, and $V_r=M_{r,s}^{-4}V_s$. Sum over $r\lt s$. ∎

### Corollary 3.8 (exponential moment)

Let $H^{(m)}_i(z)=M-V_0(i)^{-1}\log D^{(m)}_i(z)\ge0$ for $z\in(0,\frac18)$. With $\theta_0=\frac{\log(3/2)}{2(M+A)}$

```math
\int_0^{1/8}e^{\theta_0H^{(m)}_i(z)}dz\le2\qquad\text{for all }m,i\ge0 . \tag{3.7}
```

*Proof.* In the notation of the last proof $VH_i=(MV-\log|F|)+\sum_a\log|B_a|^{-1}\le3(M+A)V+\sum_a\log|z-\mathrm{Re}\,a|^{-1}$. The first term contributes a factor of at most $e^{3\theta_0(M+A)}=(\frac32)^{3/2}\lt2$. If $q=0$, this is all. Let $q\ge1$. By (3.5) $\theta_0q/V\le\frac12$. The inequality of the geometric and the arithmetic mean, and $|z-\mathrm{Re}\,a|\le|z-z_i|+|a-z_i|\lt1$, give

```math
\prod_a|z-\mathrm{Re}\,a|^{-\theta_0/V}\le\frac1q\sum_a|z-\mathrm{Re}\,a|^{-\theta_0q/V}\le\frac1q\sum_a|z-\mathrm{Re}\,a|^{-1/2},\qquad\int_0^{1/8}|z-\mathrm{Re}\,a|^{-1/2}dz\le4\cdot\tfrac14=1 .
```

So the integral is at most $2$. ∎

**The same lattice with two readings.** Lemma 3.3 goes from the smaller torus to the larger one. The proof that the vacuum energy vanishes needs the opposite direction, for $K$ levels at once and with limits in $N$. This is Lemma 1.1 and Corollary 1.2 of [energy](energy.md).


---

## 4. The auxiliary time

### 4.1 Notation

$H=\gamma_5(D_W-1)$ is the Hermitian Wilson matrix in the adjoint field of the bare links, with antiperiodic signs. The bare weight vanishes unless all plaquettes are so small that $H^2\ge\frac12$. We call such fields *admitted*. Always $\lVert H\rVert\le13$. $\Pi=\frac12(1+\mathrm{sgn}H)$. In a spin basis with $\gamma_4,\gamma_5$ real let $\mathsf J$ be the real antisymmetric spin matrix with $\mathsf J^2=-1$,
$\mathsf J\bar\gamma_\mu\mathsf J^{-1}=\gamma_\mu$, $[\mathsf J,\gamma_5]=0$. Then $\mathcal Jv=\mathsf J\bar v$ is antiunitary, $\mathcal J^2=-1$, and commutes with $H$. $a^\dagger(v)$ is linear and $a(v)$ antilinear in $v$. For a matrix $f$ commuting with $\mathcal J$ put

```math
\mathsf B^\dagger(f)=\tfrac12\sum_{\alpha\beta}(f\mathsf J)_{\alpha\beta}\,a^\dagger_\alpha a^\dagger_\beta,\qquad\mathsf B(f)=\mathsf B^\dagger(f)^\dagger\ (f=f^\dagger),\qquad\Phi=e^{\mathsf B^\dagger(1)}|\emptyset\rangle .
```

$\Psi_\Pi$ is the unit vector that fills $\operatorname{ran}\Pi$, with the phase fixed by $\Psi_\Pi=\prod_{\lambda_i>0}a^\dagger(\mathcal Jv_i)a^\dagger(v_i)|\emptyset\rangle$ in the notation of the next proof.

### Proposition 4.1 (the heat state)

On every admitted field and for $u\ge0$, with $T_u=e^{-2u|H|}$,

```math
e^{u\,a^\dagger Ha}\,\Phi=e^{\frac u2\mathrm{Tr}|H|}\,e^{D_u}\Psi_\Pi,\qquad D_u=\mathsf B^\dagger((1-\Pi)T_u)+\mathsf B(\Pi T_u) . \tag{4.1}
```

*Proof.* Since $\mathcal J$ commutes with $H$ and $\mathcal J^2=-1$, every eigenspace has an orthonormal basis of the form $v,\mathcal Jv,v',\mathcal Jv',\dots$ Let $v_i,\mathcal Jv_i$ with eigenvalues $\lambda_i$ be such a basis of the whole space. For a function $f$ and any orthonormal basis $e_k$ of eigenvectors, $\sum_kf(\lambda_k)a^\dagger(\mathcal Je_k)a^\dagger(e_k)=\sum\mathsf J_{\beta\gamma}(\sum_kf(\lambda_k)\bar e_{k\gamma}e_{k\alpha})a^\dagger_\beta a^\dagger_\alpha=2\mathsf B^\dagger(f(H))$, because $f(H)$ commutes with $\mathcal J$ and
$\mathsf J$ is antisymmetric. In the paired basis $v_i$ and $\mathcal Jv_i$ give the same term. So $\mathsf B^\dagger(f(H))=\sum_if(\lambda_i)b_i^\dagger$ with $b_i^\dagger=a^\dagger(\mathcal Jv_i)a^\dagger(v_i)$. The $b_i^\dagger$ commute and have square zero. Hence

```math
e^{u\,a^\dagger Ha}\Phi=\prod_i(1+e^{2u\lambda_i}b_i^\dagger)|\emptyset\rangle=\prod_{\lambda_i\gt0}e^{2u\lambda_i}\ \prod_{\lambda_i\lt0}(1+e^{-2u|\lambda_i|}b_i^\dagger)\prod_{\lambda_i\gt0}(1+e^{-2u\lambda_i}b_i)\ \Psi_\Pi ,
```

because $b_ib_i^\dagger|\emptyset\rangle=|\emptyset\rangle$. The product of the last two factors is $e^{D_u}$. The trace of $H$ is zero, since its diagonal blocks are multiples of $\gamma_5$. So $\sum_{\lambda_i>0}2\lambda_i=\frac12\mathrm{Tr}|H|$. ∎

### Proposition 4.2 (positivity)

Let the time circle have $2\mathsf p$ sites with the coordinates $1-\mathsf p,\dots,\mathsf p$, $\mathsf p\ge2$, with the antiperiodic sign on the links from $\mathsf p$ to $1-\mathsf p$. Let $B$ be the real local mass bilinear, $m\in\mathbb R$, $u,\beta\ge0$. For words $F$ of gluino fields with coefficients depending on links with both ends in times $1,\dots,\mathsf p$, and gauge invariant, let $\hat F$ be the operator of $F$ and

```math
\widetilde{\mathcal Z}(F)=\int\prod_edU_e\prod_pW_\beta(U_p)\ \langle\Omega_+,\hat F\,e^{mB}e^{u\,a^\dagger Ha}\Phi\rangle .
```

Then $(F,G)\mapsto\widetilde{\mathcal Z}((\vartheta F)G)$ is a positive semidefinite form.

*Proof.* Let $\mathsf R=\gamma_4\gamma_5$ combined with the reflection $\tau\mapsto1-\tau$ of sites. $\mathsf R$ is real and $\mathsf R^2=-1$. Let $\Theta$ be the antilinear map of operators that preserves the order of products, reflects the links, and acts by $\Theta a^\dagger(v)=-ia(\mathsf Rv)$, $\Theta a(v)=ia^\dagger(\mathsf Rv)$. It preserves the canonical anticommutators. For a word $F$ with $k$ gluinos $\widehat{\vartheta F}=i^{\kappa}\Theta\hat F$ with $\kappa=k\bmod2$: the reversal of the order costs $(-1)^{k(k-1)/2}$ and the factors $i$ of the field operators give $i^k$. For operators $Y,Z$ of the positive half with common parity $\kappa$ put
$[Y,Z]_\kappa=i^\kappa(\Theta Y)Z$. Odd operators of different halves anticommute, so

```math
[Y,Z]_\kappa[Y',Z']_{\kappa'}=[YY',ZZ']_{(\kappa+\kappa')\bmod2} . \tag{4.2}
```

By a gauge transformation at the times $0$ and $1-\mathsf p$ the crossing links become $1$. This does not change the integral. Let $A_+$ be the part of $a^\dagger Ha$ in the positive half. Then the part in the negative half is $\Theta A_+$. The block of $H$ from time $1$ to time $0$ is $-\gamma_5\frac{1-\gamma_4}2$, and the block from time $\mathsf p$ to time $1-\mathsf p$ is, with the sign, $+\gamma_5\frac{1+\gamma_4}2$. For $v$ in the positive half,

```math
[a(v),a(v)]_1+[a^\dagger(v),a^\dagger(v)]_1=-a^\dagger(\mathsf Rv)a(v)-a^\dagger(v)a(\mathsf Rv) . \tag{4.3}
```

On $\operatorname{ran}\frac{1-\gamma_4}2$ the spin matrix $\gamma_4\gamma_5$ acts as $+\gamma_5$, on $\operatorname{ran}\frac{1+\gamma_4}2$ as $-\gamma_5$. So the sum of (4.3) over an orthonormal basis $v$ of the range of $\frac{1-\gamma_4}2$ at time $1$ is the crossing term at the first plane, and the sum over the range of $\frac{1+\gamma_4}2$ at time $\mathsf p$ is the crossing term at the second plane. So $a^\dagger Ha=\Theta A_++A_++\mathcal C_1+\mathcal C_2$, where $\mathcal C_1,\mathcal C_2$ are sums of brackets
$[Y,Y]_1$ with coefficient $+1$. With a periodic gluino the second plane has the other sign, and the argument fails.

Similarly $e^{mB}=[e^{mB_+},e^{mB_+}]_0$ and $\Phi=[e^{Y_+},e^{Y_+}]_0\Omega_+$ with even operators $B_+,Y_+$ of the positive half. (On the empty minus states $\Phi$ creates pairs, on the filled plus states it removes pairs. $\Theta$ exchanges the two halves of these quadratic forms, since $\mathsf R$ commutes with $\mathsf J$ and exchanges the chiralities.) By Trotter's formula $e^{u\,a^\dagger Ha}$ is the limit of $\bigl(e^{\frac un\Theta A_+}e^{\frac unA_+}(1+\frac un\mathcal C_1)(1+\frac un\mathcal C_2)\bigr)^n$, uniformly on the compact set of links.
Expand. By (4.2) the integrand is a sum of terms $[Y_\alpha(F),Y_\alpha(G)]_\kappa$ with nonnegative coefficients. $\Omega_+$ is a product over the halves, and odd operators have expectation zero. So the expectation is $\overline{\langle Y_\alpha(F)\rangle}\langle Y_\alpha(G)\rangle$ for $\kappa=0$ and zero for $\kappa=1$. A plaquette that crosses a plane has the weight $W_\beta(U_-^{-1}U_+)=\langle\psi(U_-),\psi(U_+)\rangle$ with a bounded map $\psi$ into a Hilbert space, because $W_\beta$ is a product of functions of positive type. Integrating
$\langle Y_\alpha(F)\rangle\bigotimes\psi(U_+)$ and the weights of the positive half over the links of the positive half gives vectors $\mathsf K_\alpha(F)$, and $\widetilde{\mathcal Z}((\vartheta F)G)=\lim_n\sum_\alpha\langle\mathsf K_\alpha(F),\mathsf K_\alpha(G)\rangle$. ∎

The signs in (4.3) were also checked numerically (Section 9.3).

### Proposition 4.3 (locality)

Let $T=1-H^2/256$, $q=\frac{511}{512}$, and $q\lt q_1\lt q_2\lt1$. There are an integer $\mathsf k$, constants $C,c>0$, and for each link field $U$ matrices $\widehat T_n(U)$, $n\ge0$, gauge covariant and covariant under lattice symmetries, with the following properties.

(a) $\widehat T_n(x,x')$ is a finite sum of terms $\widehat T_{n,\pi}$ over sequences $\pi=(x_0=x,x_1,\dots,x_r=x')$, $r\le n/\mathsf k+\mathsf k$, of sites with $|x_i-x_{i+1}|\le2\mathsf k$. The term reads only links within $2\mathsf k$ of the points of $\pi$. For all $U$, $\sup_x\sum_\pi e^{c|\pi|}\lVert\widehat T_{n,\pi}\rVert\le Cq_1^n$, where $|\pi|$ is the diameter of the read set, and the same with $x$ replaced by any site in the read set.

(b) If $U$ is admitted, $\widehat T_n(U)=T^n$, and with $w_0=\sqrt{1-q_2}$

```math
|H|=16\sum_nf_n\widehat T_n,\quad\mathrm{sgn}H=\tfrac1{16}H\sum_nf'_n\widehat T_n,\quad e^{-2u|H|}=\sum_nf^{(u)}_n\widehat T_n,\qquad|f_n|+|f_n'|\le Cq_2^{-n},\quad|f^{(u)}_n|\le e^{-32uw_0}q_2^{-n} . \tag{4.4}
```

(c) If all plaquettes read by a term are at most $t$, $t$ small, then the terms are smooth, and their derivatives of order $i\le R+2$ in directions $|\xi_e|\le t(1+d(x,e))^{P}$ satisfy (a) with $C_it^i$ in place of $C$.

So $|H|$, $\mathrm{sgn}H$ and the kernels of $D_u$ are sums of local terms, exponentially summable in the diameter, with bounds $C$, $C$ and $Ce^{-32w_0u}$.

*Proof.* On admitted fields $\frac12\le H^2\le169$, so $0\le T\le q$. $T$ connects sites at distance at most two. For a matrix $M$ of size $12$ let $\mathrm{cl}(M)=M\min(1,q^{\mathsf k}/\lVert M\rVert)$. It commutes with $M\mapsto uMu'^{-1}$ for unitary $u,u'$. Put $\widehat T_{\mathsf k}(x,x')=\mathrm{cl}(T^{\mathsf k}(x,x'))$ and, for $n=a\mathsf k+r$, $0\le r\lt\mathsf k$, $\widehat T_n=\widehat T_{\mathsf k}^aT^r$.
Row sums of $\widehat T_{\mathsf k}$ are at most $(4\mathsf k+1)^4q^{\mathsf k}$. Fix $\mathsf k$ and $c>0$ with $e^{6\mathsf kc}(4\mathsf k+1)^4q^{\mathsf k}\le q_0^{\mathsf k}$ for some $q_0\in(q,q_1)$. The matrix $T^r$ has row sums at most a constant, for arbitrary links. This proves (a) for a fixed end point $x$, with $q_0$. If a given site is only in the read set, sum over the position $i\le r$ in the sequence near which it lies; this costs a factor $C(1+n)$, which is absorbed in $q_1^n/q_0^n$.

(b) On admitted fields $\lVert T^{\mathsf k}(x,x')\rVert\le\lVert T^{\mathsf k}\rVert\le q^{\mathsf k}$, so $\mathrm{cl}$ acts as the identity. We have $|H|=16(1-T)^{1/2}$, $\mathrm{sgn}H=\frac1{16}H(1-T)^{-1/2}$ and $e^{-2u|H|}=\exp(-32u(1-T)^{1/2})$. For $|z|\le q_2$ and $v=1-z$, $(\mathrm{Re}\sqrt v)^2=\frac12(|v|+\mathrm{Re}\,v)\ge\mathrm{Re}\,v\ge1-q_2$. So on $|z|=q_2$ the functions $(1-z)^{\pm1/2}$ are bounded and $|\exp(-32u(1-z)^{1/2})|\le e^{-32uw_0}$. Cauchy's estimate gives (4.4). The series converge since $q_1\lt q_2$.

(c) Consider one block $T^{\mathsf k}(x,x')$. In the tree gauge at $x$ the links it reads differ from $1$ by at most $C_{\mathsf k}t$. Continue them by $1$, with a cutoff, to a field on the whole lattice with plaquettes at most $C_{\mathsf k}t$. For this field $H^2\ge1-C_{\mathsf k}t$, so $\lVert T^{\mathsf k}(x,x')\rVert\le(1-\frac{1-C_{\mathsf k}t}{256})^{\mathsf k}\lt q^{\mathsf k}$. So $\mathrm{cl}$ is the identity near this field, and the block is a polynomial in the links. A derivative of order $i$ of a product acts on at most $i$ blocks, in at most $(1+n)^i$ ways, and a direction at distance at most $C(1+n)$ from $x$ costs
$t(C(1+n))^{P}$. The factor $C_i(1+n)^{C_i}q_0^n$ is at most $C_i'q_1^n$. For $D_u$ multiply the series of $T_u$ and of $\Pi$. ∎

### Proposition 4.4 (the scalar)

Let $u\ge0$. Write $\frac u2(\mathrm{Tr}|H(U)|-\mathrm{Tr}|H(1)|)=\sum_{n,\pi}(\sigma_{n,\pi}(U)-\sigma_{n,\pi}(1))$ with $\sigma_{n,\pi}=8uf_n\mathrm{tr}_{12}\widehat T_{n,\pi}$, $\pi$ closed. Give the terms with $|\pi|\le b_N$ the support of all sites within $3b_N$ of $x_0$. On fields without flagged site in the support, and with $R$ derivatives in the directions (0.2),

```math
\Bigl\lVert\sum(\sigma_{n,\pi}-\sigma_{n,\pi}(1))\Bigr\rVert_A\le C_A\,u\,\bigl\lbrace(1+b_N)^{C_j}t_N^2+e^{-cb_N}\bigr\rbrace . \tag{4.5}
```

On an arbitrary admitted field the terms with $|\pi|\le b_N$ whose support contains one of $m$ given sites add up to at most $C\,u\,(1+b_N)^4m$ in absolute value.

*Proof.* Each $\sigma_{n,\pi}$ is gauge invariant. Let $|\pi|\le b_N$ and let the support be free of flags. In the axial gauge at $x_0$ the links read are $e^{ta_e}$ with $t=t_N$, $|a_e|\le C(1+b_N)$. Along $e^{\theta ta}$, $0\le\theta\le1$, all plaquettes are at most $C(1+b_N)^2t$, so Proposition 4.3(c) applies. The derivative of $\sigma_{n,\pi}$ at $1$ is a linear form on a sum of copies of $\mathfrak{su}(2)$ that is invariant under simultaneous conjugation, hence zero. So the value is at most the second derivative times $(C(1+b_N)t)^2$. A first derivative contains one
direction and, by the same reason, one argument $ta$. Derivatives of order at least two contain two directions of size $t(1+Cb_N)^{P}$. The gauge transformation is held fixed when one differentiates, which is allowed because $\sigma_{n,\pi}$ is invariant. Sum over $n,\pi$ with (4.4). The cover number of the support is bounded. Terms with $|\pi|\gt b_N$ have $e^{-cb_N/2}$ from half of the exponential weight, and their cover number is at most $C(1+|\pi|/b_N)$, which the other half pays.
The last claim follows from (a): the number of $x_0$ within $3b_N$ of one of the sites is at most $C(1+b_N)^4m$, and the sum over $n,\pi$ with fixed $x_0$ is at most $Cu$. ∎

### Proposition 4.5 (starting data of the comparison theory)

Let $u=b_N$. After extraction of the number $\frac u2\mathrm{Tr}|H(1)|$ the vector $\prod_pW(U_p)\,e^{u\,a^\dagger Ha}\Phi$ has the form (0.1) at level $N$, with the same classical and stationary parts as the overlap theory, and with corrections $\widetilde E_N$, $\widetilde K_N$ that satisfy

```math
\lVert\widetilde E_N\rVert\le x_N^{-1}S_N^{K_1},\qquad\lVert(\widetilde E_N)_{\text{terms with slots, not in }E_N}\rVert\le C'_je^{-c'_jb_N},\qquad\lVert\widetilde K_N\rVert\le C'_je^{-c'_jS_N^2} ,
```

with $K_1$ depending on $J_N$ only.

*Proof.* By (4.1) the vector is that of the overlap theory with the additional factor $e^{\sigma}e^{D_u}$ in front of $\Psi_\Pi$, $\sigma=\frac u2(\mathrm{Tr}|H|-\mathrm{Tr}|H(1)|)$.

*Fields without flags.* Then $\Pi=P_N(U)$, and $D_u$ consists of two creating letters in $\ker P_N$ or two removing letters in $\operatorname{ran}P_N$. It is a regular term with two slots. By Proposition 4.3 its norm is at most $C'_jh^2e^{-32w_0u}$ with moments included. $\sigma$ is a regular term without slots with the bound (4.5), and $b_N(1+b_N)^Ct_N^2\le x_N^{-1}S_N^3$. Add (I7).

*Fields with flags.* Let $U_{\ast}$ be the repaired field and $P_{\ast}=P_N(U_{\ast})$ the reference projection of (0.1). $U$ and $U_{\ast}$ differ only on links in a set $\mathcal S$ near flagged sites. Split $D_u(U)=D_u(U_{\ast})+\delta D$, where $\delta D$ consists of the local terms of Proposition 4.3 that read a link of $\mathcal S$. The factor $e^{-D_u(U_{\ast})}e^{D_u(U)}$ is the solution at $r=1$ of $\frac d{dr}\mathsf W_r=(e^{-rD_u(U_{\ast})}\delta D\,e^{rD_u(U_{\ast})})\mathsf W_r$. Conjugation by $e^{rD_u(U_{\ast})}$ maps a letter to a combination of letters with an exponentially decaying
kernel. So $\mathsf W_1$ is a sum of ordered products of quadratic words attached to paths that meet $\mathcal S$. By (I6), $\Psi_{\Pi(U)}=\mathsf Q\Psi_{P_{\ast}}$, and the word sum of $\mathsf W_1\mathsf Q$ is at most $e^{C'_j|\mathcal S|}$. The terms of $D_u(U_{\ast})$ and of $\sigma$ whose support contains no flagged site are the regular terms from above. All others are factors attached to the regions with flags: by the last claim of Proposition 4.4 they cost at most $\exp\lbrace C'_ju(1+b_N)^4m\rbrace$ for $m$ flagged sites, and the terms longer than $b_N$ are attachments of size
$C'_jue^{-cb_N}$ in the sense of Lemma 1.6 of `expansion.md`. A flagged region with $m$ flags carries the factor $e^{-c'_jS_N^2m}$ from the gauge action, see (I7). By Lemma 1.2(i), $u(1+b_N)^4\le C(1+b_N)^5\le S_N^{1/10}\cdot C\ll S_N^2$. So half of the gain pays for all these factors, and Lemma 1.5 of `expansion.md` gives the packing with the stated bound. ∎

**Remark 4.6.** $D_u$ changes the number (creating minus removing slots) by $\pm2$. In the overlap theory this number is a multiple of four in every term. So the comparison theory needs one more direction, the pair of two letters of the same type. It is the subject of Section 8. The mass exponential $e^{mB}$ is kept to the left of the starting vector and enters the first integration.

---

## 5. One insertion in one step

### 5.1 Readings and the statement

Let $\mathcal B_r$ be the space of closed two-forms on $\mathbb R^4$ whose components are homogeneous polynomials of degree $r$, and $\mathcal X_l$ the homogeneous polynomials of degree $l$ with values in $\mathbb C^4$, both tensored with the adjoint colour space. For $B\in\mathcal B_r$ let
$\mathsf A_B(x)_\mu=\frac{1}{r+2}\sum_\rho x_\rho B_{\rho\mu}(x)$, so $d\mathsf A_B=B$. $\mathcal V_w$ is the space of colour invariant multilinear forms in $B_i\in\mathcal B_{r_i}$ $(i\le n)$ and $\xi_i\in\mathcal X_{l_i}$ $(i\le k)$ with $\sum(2+r_i)+\sum(\frac32+l_i)=w$, with the usual symmetry. There is no nonzero form with $0\lt w\lt3$. For an insertion $G$ of level $s$ with root $o$ put

```math
(P_wG)(B;\xi)=h_s^k\,\partial_{\varepsilon_1}\cdots\partial_{\varepsilon_n}\Big|_0\sum_XG^{(k)}_X\bigl(e^{t_s\sum\varepsilon_i\mathsf A_{B_i}}\bigr)[\mathsf P\xi_1,\dots,\mathsf P\xi_k] . \tag{5.1}
```

The potentials are integrated over unit links with origin $o$. $\mathsf P$ is $1-P_s(1)$ on creating and $P_s(1)$ on removing slots, on the infinite cover. The sum is over *short* terms, those with $n(X)\lt m_s:=\lceil L_s^{1/3}\rceil$. Insertions are *normalized*: every short term without slots vanishes at $U=1$ where its indicator is one. The outputs of a step have this property after the extraction of numbers, and so do the stencils of Lemma `lem:fields-stencil`.

If $w\le J_s$, or $w\le J_s-\frac12$ for odd $2w$, then $|P_wG|\le C_j\lVert G\rVert_1$. Indeed for $n\ge1$ the degree $r_i+1$ of a potential is at most $w-1-\dots\le J_s-3$, since an invariant has at least two factors, the total degree of the $\xi_i$ is at most $J_s-3$, $n\le J_s+1$, and the kernel of $\mathsf P$ decays exponentially. So the weights in (0.2), (0.3) control all moments.

By Lemma `lem:fields-stencil` of the article there is for each $V\in\mathcal V_w$ an insertion $G_V$ of bounded range with $P_wG_V=V$, $P_{w'}G_V=0$ for $w'\lt w$ and $\lVert G_V\rVert\le C_j|V|$.

**The marked step.** Add $\sigma G^u$ to the exponent $E_{s+1}$, and its exceptional part to $K_{s+1}$. Perform the step with the couplings, thresholds and wave factor of the unmarked step. By (I4) with the algebra extended by $\sigma$, the output has again the form (0.1). $T_sG^u$ is the coefficient of $\sigma$ in the corrections, with root the parent $o'$ of $u$, after extraction of the coefficient $u_s(G^u)$ of the number. The number consists of the values $F(1)$ of the short terms $F$ without slots, taken with the indicator one. What remains is $1_X(F-F(1))$, and $-(1-1_X)F(1)$, which is nonzero only on fields with a flagged site in $X$. By the last statement of Corollary 7.5 of `expansion.md` it is included in the exceptional part, at the cost $C'_je^{-c'_jS^2}|F(1)|$.

### Theorem 5.1

Let $D=J_s\le j=J_{s+1}$. For every finite list of exponents $A$ there are $C_j$, $\Lambda(j)$, $\eta(j)$, $\mathsf X(j)$ in the order of choices of Lemma 1.1 such that for $L\ge\Lambda(j)$, $h_{s+1}\ge\eta(j)$, $x_s\ge\mathsf X(j)$ the following holds for all $s\lt N$, all $N$ and all periods with $n_s\ge b_s^2$. Let $G$ be an insertion of level $s+1$ with a definite parity.

(i) Let $w\in\frac12\mathbb Z$ have the parity of $G$, $w\le D+1$, and let $P_{w'}G=0$ for all $w'\lt w$. Then

```math
\lVert T_sG\rVert_A+|u_s(G)|\le C_jL^{-w}\lVert G\rVert_1 . \tag{5.2}
```

(ii) If moreover $w\le D$, then, with $H_w=(t_s/t_{s+1})^n(h_s/h_{s+1})^k$ on forms with $n$ curvatures and $k$ spinors,

```math
\lVert P_wT_sG-L^{-w}H_wP_wG\rVert+\sum_{w'\lt w}\lVert P_{w'}T_sG\rVert\le C_jL^{-w-1}\lVert G\rVert_1,\qquad\lVert H_w^{-1}\rVert\le2^k . \tag{5.3}
```

The same holds for $s+1=N$ and the raw stencils $G_V$ without indicator functions, with $|V|$ in place of $\lVert G\rVert_1$.

This is Proposition `prop:fields-linear` of the article. (There $\lVert G\rVert$ is any of the norms with $A\ge1$. For odd $2w$ the condition $w\le D$ means $w\le D-\frac12$.)

The proof occupies 5.2–5.6. We put $\lVert G\rVert=\lVert G\rVert_1$ and $t=t_{s+1}$, $t'=t_s$. By Lemma 1.2 every quantity of the form $p\,(g+t+S^{-1}+e^{-c'_jb}+e^{-c'_jS^2})$ with finitely many scale polynomials that contain no power of $S$ in front of $S^{-1}$ is at most $L^{-D-3}$. We call such quantities *negligible*. (The coefficient of $S^{-1}$ in (0.6) contains no power of $S$, and $S\ge L^{2(D+4)}$ for large $x$.)

### 5.2 Reduction to one occurrence

**Lemma 5.2.** *Up to an error of norm at most a negligible factor times $\lVert G\rVert$, $T_sG+u_s(G)$ is the sum over the regular terms $f=G_{X,I}$ of*

```math
\mathcal T f(U)=\int d\nu(Z)\,\chi(Z)\,\sum_M\pm f(V(U,Z))\prod_{(i,i')\in M}\mathsf Q(i,i')\prod_{i\notin M}\Bigl(\sum_Y\mathsf E(i,Y)\Psi_Y\Bigr), \tag{5.4}
```

*with the normalized local law $\nu$, partial pairings $M$ of the slots of $f$, and an even function $\chi$ that restricts to $|Z_e|\le c'_jS$ near the support.*

*Proof.* The marked term $\sigma f$ is one more label $\ell_0$. Since $\sigma^2=0$ it occurs at most once. Its cost $\varepsilon(\ell_0)$, including derivatives, open slots and the output weight, is at most $p$ times its share of $\lVert G\rVert$ (see Lemma 5.3 for the slots; a derivative costs a power of $1+b+S+n$). Consider all contributions in which $\ell_0$ is joined with $k'\ge1$ other labels. In the proof of Lemma 1.3 of `expansion.md` root the tree at $\ell_0$. The sum over the other labels is at most
$\varepsilon(\ell_0)\sum_{k'\ge1}(4\mathsf vB)^{k'}\le\varepsilon(\ell_0)\,p\,g$ by (0.9). This applies to the first connected sum, to the logarithm (Lemma 1.4 there) and to the restoration of the regular exponential next to exceptional terms (Lemma 1.5 there), where the marked term may also be one of the omitted ones. Each of these steps costs a scale polynomial.
Contributions with a seed, and the exceptional part of $G$, have the factor $C'_je^{-c'_jS^2}$. A term of the exceptional part of $G$ contains a flagged fine site, hence a seed. The change of the wave factor from $0$ to $z_s$ costs $p|z_s|\le p\,g$. What remains is $\ell_0$ alone in its cluster in all three steps. ∎

**Lemma 5.3 (slots).** *Give incoming and outgoing slots the weight $h=h_{s+1}$. For a term with $d$ slots, cover number $n$, the sum over pairings and outgoing slots in (5.4), with the weight $e^{An'}$ of (0.10) and with the moment $(1+d_{o'})^P$, relative to the share of $f$ in $\lVert G\rVert$, is at most*

```math
C_je^{-n/2}\Bigl\lbrace(C_jL^{-3/2})^d+C_jL^{-j-3}(\tfrac12)^{d-2}1[d\ge2]\Bigr\rbrace , \tag{5.5}
```

*where the second term contains all contributions with at least one pair.*

*Proof.* By (0.10) the weight is at most $C_je^{C_jAn/L}\,e^{C_jAd}\,e^{C_jAl/b}$. For $L\ge4C_jA$ the first factor is at most $e^{n/4}$. The third is paid by a small part of the exponential weight in the length, for $b\ge b(j)$. The factor $e^{C_jAd}$ is absorbed in the constant of each slot. An outgoing slot has distance at most $1+d_o(I)/L+l_i$ from $o'$, so $(1+d_{o'})^P\le C_j(1+d_o(I))^P\prod(1+l_i)^P$, and the last product is
contained in the row sums (0.8). An open slot thus costs $C_jL^{-3/2}$.

In a pair call the smaller slot sender and the other one receiver. Give the receiver the factor $\sqrt{\varkappa_L}/h$ and the sender $\sqrt{\varkappa_L}/h$, whose product is $\varkappa_L/h^2$. Drop the condition that senders and receivers match. The sum over the partner is at most $\varkappa_L$, because the slots of $f$ are distinct. So the sum with a given nonempty set of pairs is at most the sum over nonempty even sets of paired slots of $(\sqrt{\varkappa_L}/h)^{\#}(C_jL^{-3/2})^{d-\#}$,
at most $\binom d2\frac{\varkappa_L}{h^2}(C_jL^{-3/2}+\frac{2\sqrt{\varkappa_L}}h)^{d-2}$. Choose $h$ with $C_j\varkappa_L/h^2\le L^{-j-3}$ and $L$ with $C_jL^{-3/2}+2\sqrt{\varkappa_L}/h\le\frac14$. Then $\binom d24^{2-d}\le C2^{2-d}$. ∎

*Consequences.* Terms with $n\ge m_{s+1}=\lceil L^{1/3}\rceil$ cost at most $C_je^{-n/2}\le C_jL^{-D-2}$, because $L^{D+2}\le n^{3(D+2)}$ and $n^{3(D+2)}e^{-n/2}\le C_j$. Terms with a pair cost at most $C_jL^{-j-3}\le C_jL^{-D-3}$. If $\frac32d\ge w$, the terms without pair cost at most
$C_jL^{-w}$: with $d_0=\lceil\frac23w\rceil$ this is $(C_jL^{-3/2})^{d_0}(\frac12)^{d-d_0}$. The same bounds hold for the number $u_s$. So **we consider from now on short terms with $k$ open slots, $\frac32k\lt w\le D+1$, and no pair.**

### 5.3 A common ball, flat ends, and the size of the arguments

*Common ball.* A short term has old diameter at most $(2b_{s+1}+1)\lceil L^{1/3}\rceil$, which is at most $C b_s$ in coarse units, with $C$ absolute. Keep kernels of length at most $b_s$ and let $\mathsf D_{o'}$ be the ball of radius $C_jb_s$ about $o'$ that contains all supports, paths and tests in question. Its cover number is at most $C_j$, and $L(J_s)$ is so large that this is smaller than $m_s$. Let $\chi_X$, $\chi_{\mathsf D}$ be the indicators that a support $X$, respectively $\mathsf D_{o'}$, contains no
flagged site. Write $\chi_Xf=\chi_{\mathsf D}f+(\chi_X-\chi_{\mathsf D})f$. The second term vanishes unless $\mathsf D_{o'}$ contains a flagged site. It is kept as a separate attachment that contains this site in its support. Its size is at most $p\lVert G\rVert$ in hit norm, and Lemma 1.5 of `expansion.md` joins it to the exceptional term with this flag, which costs $e^{-c'_jS^2}$. So it is negligible. After this replacement all short terms are summed on the same domain, and cancellations between them can be used. Kernels of length greater than $b_s$ cost $e^{-c'_jb_s}$. We may add
and remove them, so the flat sums below run over the infinite cover, with the antiperiodic sign for each winding.

*Flat ends.* Transport the colour index of each slot of $f$ along a fixed path to $o$, and include the inverse transport in the end. The transported coefficient is a function of the links that changes under a gauge transformation $\gamma$ only by the rotation with $\gamma(o)$ in each slot. Replacing the ends by their values at $U=V=1$, and removing their dependence on output directions, costs $p\,t$. This is negligible. By (I3) $\mathsf E=\mathsf P\mathsf E$ at the flat field, with the fine projection $\mathsf P$. Move $\mathsf P$ to the coefficient. So $f$ is replaced by $\tilde f(\cdot)=f(\cdot)[\mathsf P\,\cdot,\dots,\mathsf P\,\cdot]$, whose weighted sum over
slots, with $P$ moments, is at most $C_j$ times that of $f$.

*Arguments.* Put $\hat f(a)=\tilde f(e^{ta})$. It satisfies, for $i\le R$ and on the domain of integration,

```math
|D^i\hat f(a)[v_1,\dots,v_i]|\le C_j|f|_o\prod|v_i|_{\rm dir} . \tag{5.6}
```

By (I2) the argument is $a=\bar a+\mathsf e$ with $\bar a=\frac{t'}t\mathsf A\mathsf y$, $\frac{t'}t\le2$, $|\mathsf y_{b'}|\le C(1+d(o',b'))$. The $i$-th derivative of $\mathcal Tf$ in directions $t'\mathsf y_1,\dots,t'\mathsf y_i$ is the mean of $D^i\hat f(a)[\bar a_1,\dots,\bar a_i]$, $\bar a_q=\frac{t'}t\mathsf A\mathsf y_q$, plus terms that contain $\mathsf e$, one of its derivatives or a higher derivative of $a$. The latter are bounded by (5.6) with at most $R$ derivatives of $\hat f$ and by moments of $1+|Z|$. They are negligible.

### 5.4 Polynomial arguments

**Lemma 5.4.** *Let $\mathsf y$ be a coarse link field with $|\mathsf y_{b'}|\le(1+d(o',b'))^P$. Then*

```math
\tfrac{t'}t\mathsf A\mathsf y=\sum_{i=0}^{P-1}\mathsf a_i+\mathsf a_{\ast},\qquad|\mathsf a_i|_{\rm dir}\le C_jL^{-1-i},\quad|\mathsf a_{\ast}|_{\rm dir}\le C_jL^{-1-P}, \tag{5.7}
```

*where $\mathsf a_i$ is the integral over unit links of a homogeneous polynomial one-form $\mathsf p_i$ of degree $i$ about $o$ whose coefficients are at most $C_jL^{-1-i}$. In particular $|\frac{t'}t\mathsf A\mathsf y|_{\rm dir}\le C_jL^{-1}$.*

*Proof.* Let $\phi_\mu(x)=\frac{t'}t(\mathsf A\mathsf y)_\mu(o+x)$. By (0.5) and $1+d(o',b')\le(1+d(o',e))(1+d(e,b'))$,

```math
|\nabla^i\phi_\mu(x)|\le C_jL^{-1-i}(1+|x|/L)^P,\qquad0\le i\le P\le j-1 . \tag{5.8}
```

Let $\phi^{\rm N}$ be the Newton polynomial of $\phi_\mu$ at $o$: $\phi^{\rm N}(x)=\sum_{|\alpha|\lt P}\nabla^\alpha\phi(0)\binom x\alpha$. Its terms of order $i$ are at most $C_jL^{-1-i}(1+|x|)^i$. For $|x|\le L$ the remainder is a sum of at most $C_j(1+|x|)^P$ differences of order $P$ at points at distance at most $C|x|$ from $o$: apply $\phi(x+e)=\phi(x)+\nabla\phi(x)$ along the coordinate directions and use $\binom{x}{i}$-identities; for negative coordinates telescope backwards with differences at shifted points. So it is at most $C_jL^{-1-P}(1+|x|)^P$. For
$|x|\gt L$ estimate $\phi$ and $\phi^{\rm N}$ separately: $L^{-1}(1+|x|/L)^P\le2^PL^{-1-P}(1+|x|)^P$, and $L^{-1-i}(1+|x|)^i\le L^{-1-P}(1+|x|)^P$ for $i\lt P$. Collect $\phi^{\rm N}$ by homogeneous degrees. A term of order $i$ contributes to degrees $i'\le i$ with coefficients at most $C_jL^{-1-i}\le C_jL^{-1-i'}$. Finally $\mathsf p\mapsto\int_0^1\mathsf p_\mu(x+\tau e_\mu)d\tau$ maps polynomials of degree less than $P$ to themselves and is the identity plus terms of lower degree. Its
inverse has the same structure. ∎

**Lemma 5.5 (homotopy).** *A homogeneous polynomial one-form $\mathsf p$ of degree $i$ is*

```math
\mathsf p=\mathsf A_B+d\chi,\qquad B=d\mathsf p\in\mathcal B_{i-1},\qquad\chi(x)=\frac1{i+1}\sum_\rho x_\rho\mathsf p_\rho(x), \tag{5.9}
```

*with $B=0$ if $i=0$. The integral of $d\chi$ over a link is a difference of $\chi$, and $\chi(0)=0$.*

*Proof.* $\partial_\mu(x_\rho\mathsf p_\rho)=\mathsf p_\mu+x_\rho\partial_\mu\mathsf p_\rho$ and $x_\rho(\partial_\rho\mathsf p_\mu-\partial_\mu\mathsf p_\rho)=i\,\mathsf p_\mu-x_\rho\partial_\mu\mathsf p_\rho$, by Euler's identity. Add. The factor in $\mathsf A_B$ is $1/(r+2)$ with $r=i-1$. ∎

**Lemma 5.6 (gradients).** *Let $\chi$ be a function on the sites of the support with $\chi(o)=0$, $|\chi|\le p(1+n)^{C}$, and $1\le i\le R$. Then $D\hat f(0)[\nabla\chi]=0$, and*

```math
|D^i\hat f(0)[\nabla\chi,v_2,\dots,v_i]|\le p\,(1+n)^{C}\,t\,|f|_o\prod|v_q|_{\rm dir} .
```

*Proof.* For the gauge transformation $\gamma_\tau=e^{-t\tau\chi}$ one has $\gamma_\tau(x)e^{ta_e}\gamma_\tau(x')^{-1}=e^{ta_e(\tau)}$, $e=(x,x')$, with $\frac{d}{d\tau}a_e(\tau)|_0=(\nabla\chi)_e+\mathsf r_e(a)$. $\mathsf r$ is linear in $\chi$, vanishes at $a=0$, and its derivatives of order $q\ge1$ at $a=0$ are at most $C t^q|\chi|\prod|v|$, because $a$ occurs only in the combination $ta$. Since $\gamma_\tau(o)=1$, $\hat f$ is invariant, so
$D\hat f(a)[\nabla\chi+\mathsf r(a)]=0$ near $a=0$. At $a=0$ this is the first claim. Differentiate $i-1$ times in the directions $v_2,\dots,v_i$ at $a=0$. One term is the expression in question. In every other term at least one derivative acts on $\mathsf r$, and $\hat f$ is differentiated at most $i-1$ times. ∎

**Lemma 5.7 (slots).** *Let $k\ge1$, let $\tilde f$ be a coefficient of $k$ slots at $x_1,\dots,x_k$, and $\mathbf E(\mathbf x;\mathbf Y)=\prod_q\mathsf E(x_q,Y_q)$. Then $\mathbf E=\sum_{l\lt P}\mathbf E_l+\mathbf E_{\ast}$, where $\mathbf E_l$ is a homogeneous polynomial of degree $l$ in $\mathbf x-o$. Summed over $\mathbf Y$ with the weight $(1+d_{o'}(\mathbf Y))^P$*

```math
\lVert\text{coefficients of }\mathbf E_l\rVert\le C_jL^{-\frac32k-l},\qquad\lVert\mathbf E_{\ast}(\mathbf x;\cdot)\rVert\le C_jL^{-\frac32k-P}(1+d_o(\mathbf x))^P . \tag{5.10}
```

*Proof.* As in Lemma 5.4 with the $4k$ coordinates $\mathbf x$. A product of $i\le P\le j-2$ differences distributes over the factors and costs $C_jL^{-\frac32k-i}(1+d_o(\mathbf x)/L)^P$ by (0.8), since $1+d_{o'}(\mathbf Y)\le(1+d_o(\mathbf x)/L)\prod(1+|x_q/L-Y_q|)$ up to a constant. For $d_o(\mathbf x)\le L$ the remainder is a sum of at most $C_j(1+d_o)^P$ differences of order $P$. For $d_o(\mathbf x)\gt L$ estimate all parts separately. Only the moment $P$ of the farthest slot is used. ∎

### 5.5 The count, proof of (5.2)

Take the main term $D^i\hat f(\bar a)[\bar a_1,\dots,\bar a_i]$ of 5.3, $0\le i\le R$, contracted with $\mathbf E$. Expand it at $\bar a=0$ by Taylor's formula until $R$ arguments are present. The term with $R$ arguments costs at most $C_jL^{-R}L^{-\frac32k}\le C_jL^{-D-1}$ by (5.6) and Lemma 5.4; the segment stays in the domain by (I2). In all other terms the derivative $D^m\hat f(0)$, $m\lt R$, is taken at the flat field. Insert (5.7), (5.9) in each argument. Arguments
$d\chi$ are negligible by Lemma 5.6. For $k\ge1$ insert Lemma 5.7. So an argument is of one of two kinds:

* *curved*, $\mathsf A_B$ with $B\in\mathcal B_r$, $0\le r\le P-2$, cost $C_jL^{-2-r}$;
* a *remainder* $\mathsf a_{\ast}$, cost $C_jL^{-1-P}=C_jL^{-D+1}$.

The slots are a polynomial of degree $l\lt P$ with cost $C_jL^{-\frac32k-l}$ or the remainder with cost $C_jL^{-\frac32k-P}$.

*Terms without remainder.* The coefficient polynomial of degree $l$ is a sum of products of monomials in the single $x_q$, with spinor and colour coefficients. The value of the term is the form (5.1) of weight $w'=\sum(2+r_i)+\frac32k+l$, applied to these data and summed over the short terms $f$, up to the change from transports to $o$ to none, which costs $p\,t$. Here we use that $\tilde f$ contains the projections $\mathsf P$. So the sum over the short terms vanishes if $w'\lt w$. If $w'\ge w$ its cost is $C_jL^{-w'}\le C_jL^{-w}$.

*Terms with a remainder.*

* $k=0$. $\hat f(0)=0$, since $G$ is normalized. $D\hat f(0)=0$, because it is a colour invariant linear form on copies of the adjoint representation. So $m\ge2$. Besides $\mathsf a_{\ast}$ there is another argument, which costs at most $C_jL^{-2}$. Total $L^{-D+1-2}=L^{-D-1}$.
* $k=1$. $\hat f(0)=0$, since there is no invariant vector in the adjoint representation. So $m\ge1$. With $\mathsf a_{\ast}$ the cost is $L^{-\frac32-D+1}=L^{-D-\frac12}$. With the remainder of the slot and one argument it is at most $L^{-\frac32-P-2}=L^{-D-\frac32}$. The parity is odd, so $w\le D+\frac12$.
* $k\ge2$. The remainder of the slots costs $L^{-\frac32k-P}\le L^{-D-1}$, and $\mathsf a_{\ast}$ costs $L^{-\frac32k-D+1}\le L^{-D-2}$.

All these are at most $C_jL^{-w}$. The number of terms is bounded by a constant $C_j$. The output lies on the common ball with bounded cover number, so its weight is a constant $C_j$. The number $u_s(G)$ is the value at $U=1$, that is $\mathsf y=0$, of the short output terms without slots. For an input term without slots $\hat f(0)=D\hat f(0)=0$, so its value is at most $C_j\sup|\mathsf e|^2$ and negligible. An input term with slots must be contracted completely, which costs $C_jL^{-j-3}$. Long terms and nonprincipal terms were estimated in 5.2. This proves (5.2). ∎

*Remark.* For $w=3$ (even) or $w=\frac72$ (odd) the hypothesis is empty. The cancellations used then, $D\hat f(0)=0$, $\hat f(0)=0$ for $k=1$, and Lemma 5.6, hold for each term $f$ separately.

### 5.6 The readings of the output, proof of (5.3)

Let $w\le D$ in the parity of $G$, $V=P_wG$. The insertion $G-G_V$ satisfies $P_{w'}(G-G_V)=0$ for all $w'\le w$. The next weight of the same parity is $w+1$. So (5.2) gives $\lVert T_s(G-G_V)\rVert\le C_jL^{-w-1}\lVert G\rVert$, and its readings have the same bound. It remains to compute $P_{w'}T_sG_V$, $w'\le w$. By 5.2 and 5.3 it is, up to $C_jL^{-w-1}|V|$, the reading of the principal term with flat ends (note $w+1\le D+1$, and for odd $w$ the errors above are at most $L^{-D-\frac12}\le L^{-w-1}$).

The output test consists of coarse potentials $\mathsf A_{B_i}$, $B_i\in\mathcal B_{r_i}$, and slot tests $\mathsf P'\xi_i$, $\xi_i\in\mathcal X_{l_i}$, of total weight $w'\le w$. So $r_i+1\le D-3$ and $\sum l_i\le D-3$. The derivatives in $\varepsilon$ at $0$ produce $D^n\hat f(0)$ with the arguments $\frac{t'}t\mathsf A\mathsf A_{B_i}$.

*Polynomials are reproduced.* Let $\mathsf q$ be a polynomial link field of degree $d\le j-1$. By the exponential decay (0.5) $\mathsf A\mathsf q$ is defined, and by (I1)

```math
(\mathsf A\mathsf q)(x)=\sum_l\bigl[\mathsf m_l(-i\partial_z)\,e^{2\pi il\cdot x/L}\mathsf q(z)\bigr]_{z=x/L}=\bigl[\mathsf m_0(-i\partial)\mathsf q\bigr](x/L),
```

because $\mathsf m_l$ vanishes at $0$ to order $j\gt d$ for $l\ne0$. (Differentiate the action on plane waves $e^{ip\cdot z}$ at $p=0$.) So $\mathsf A\mathsf q$ is a polynomial of degree $d$ with top part $L^{-1}\mathsf q_{\rm top}(x/L)=L^{-1-d}\mathsf q_{\rm top}(x)$, and its part of degree $d'\lt d$ is at most $C_jL^{-1-d'}$. A change of the origin from the root of the block to $o$ is a shift by at most $\frac12$ in coarse units and only changes lower degrees within these bounds.
Hence $\mathsf A\mathsf A_{B}$ equals $L^{-2-r}\mathsf A_{B}$ plus $\mathsf A_{B'}$ with $B'\in\mathcal B_{r'}$, $r'\lt r$, of size $C_jL^{-2-r'}$, plus gradients, by Lemma 5.5.

*Slots.* In the same way, by (I3) and $l_i\le D-3\lt j-1$, $\mathsf E\mathsf P'\xi$ is a polynomial of degree at most $l=\deg\xi$ whose coefficients of degree $l'$ are at most $C_jL^{-\frac32-l'}$. Its top part is $L^{-\frac32-l}\mathsf P(0)\xi$, since $\mathsf P'(0)=\mathsf P(0)$ and the principal alias is $L^{-3/2}$ times the identity on this band. The polynomial $\mathsf P(L^{-\frac32-l}\xi)$ has the same top part. The difference $\mathsf q$ has degree less than $l$ and satisfies $\mathsf P\mathsf q=\mathsf q$, because $\mathsf E=\mathsf P\mathsf E$. So $\mathsf E\mathsf P'\xi=\mathsf P(L^{-\frac32-l}\xi+\mathsf q)$.

Insert this. The reading is $L^{-w'}(t'/t)^n(h_s/h_{s+1})^k\,(P_{w'}G_V)(B;\xi)$ plus terms $(P_{w''}G_V)$ of lower weights $w''\lt w'$, plus negligible terms. (The factor $h_s^k/h_{s+1}^k$ appears because (5.1) is formed with $h_s$ on the output and with $h_{s+1}$ on the input.) Since $P_{w''}G_V=0$ for $w''\lt w$ and $P_wG_V=V$, the reading is zero for $w'\lt w$ and $L^{-w}H_wV$ for $w'=w$, up to negligible terms. This proves (5.3). By Lemma 1.2(ii) $t_s\ge t_{s+1}$, and $h_{s+1}\le2h_s$, so $\lVert H_w^{-1}\rVert\le2^k$.

*The raw first step.* At $s+1=N$ the raw stencil has no indicator. Split $1=\chi+(1-\chi)$ with the indicator $\chi$ of its support. On the second part assign the stencil to a flagged site. Its value is at most $C_jt_N^{-n}$, a power of $x_N$, and the flagged site contributes $e^{-c'_jS_N^2}$. So this part is negligible. Raw slots act on the filled state, which projects them. The bounds for the ends are the same. For $\chi G_V$ the proof above applies. ∎

---

## 6. Profiles, the basis of local fields, and the change of the starting level

The constructions here are those of `thm:columns` and of `overlap_schedule_columns_dec26.md` §§3–4. They use the outside manuscript only through Theorem 5.1. We give the complete argument, because the constants matter.

### 6.1 Profiles

An insertion may depend linearly on a function $\Phi$ of $q$ points $y_1,\dots,y_q\in\mathbb R^4$ ("labels"), smooth. Put

```math
\rho_s=b_s^2a_s,\qquad\frac1L\le\frac{\rho_{s+1}}{\rho_s}\le\frac4L,\qquad b_sa_s\le\rho_s,\qquad b_{s+1}a_{s+1}\le\frac{2\rho_s}L . \tag{6.1}
```

For a fixed number $D_{\ast}$ and a box $Y$ let $\lVert\Phi\rVert_{s,Y}$ be the maximum over $m$ of $\rho_s^m\sup_Y\sum|\partial\cdots\partial\Phi|$, where the sum runs over ordered sequences of $m$ derivatives with at most $D_{\ast}+1$ at each point $y_i$. In the norm of $G$ the coefficient $|G_{X,I}|$ is the supremum over $\Phi$ with $\lVert\Phi\rVert_{s,Y(X)}\le1$, where $Y(X)$ is the box hull of the fine blocks below $X$. This supremum is inside the sum over $X,I$. $Y(X)$ has diameter at most $C(1+n(X))b_sa_s$, since the blocks below $X$ add a geometric series of spacings.

For a root $o$ let $\mathsf m^{[\alpha]}_{o,s}(y)=\frac1{\alpha!}\prod(\frac{y-o}{\rho_s})^\alpha$, $\alpha$ a multi-index on the $4q$ coordinates. For $\bar w$ in the parity of $G$ let $\mathcal PG=(P_wG(\mathsf m^{[\alpha]}))_{w+|\alpha|\le\bar w}$, $w_{\min}=3$ (even) or $\frac72$ (odd).

**Lemma 6.1.** *Let $\bar w\le J_s$ and $\mathcal PG=0$ at level $s+1$, or $\bar w\lt w_{\min}$ and no condition. Then*

```math
\lVert T_sG\rVert_A+|u_s(G)|\le C_jL^{-\max(\bar w+1,w_{\min})}\lVert G\rVert_2 . \tag{6.2}
```

*Proof.* If $\bar w\lt w_{\min}$ use (5.2) with $w=w_{\min}$; by the remark at the end of 5.5 it holds with the supremum over $\Phi$ inside the sums. Otherwise put $m=\bar w-w_{\min}+1$ and expand $\Phi$ at the input root $o$: $\Phi=\sum_{|\alpha|\lt m}c_\alpha(\Phi)\mathsf m^{[\alpha]}_{o,s+1}+\Phi_{\ast}$. For $\lVert\Phi\rVert_s\le1$, $|c_\alpha|\le(\rho_{s+1}/\rho_s)^{|\alpha|}\le(4/L)^{|\alpha|}$. The insertion $G(\mathsf m^{[\alpha]})$ has zero readings of weights up to $\bar w-|\alpha|$, and its norm is
at most $C_j\lVert G\rVert_2$, where one unit of the exponent pays for $(1+n)^{|\alpha|}$. By (5.2) with the weight $\bar w-|\alpha|+1\le D+1$ it contributes $C_j4^{|\alpha|}L^{-|\alpha|}L^{-(\bar w-|\alpha|+1)}$. For derivatives of $\Phi_{\ast}$ of order less than $m$ use Taylor's formula for this derivative, for higher orders use the norm of $\Phi$. Both give
$\lVert\Phi_{\ast}\rVert_{s+1,Y(X)}\le C_j(1+n)^m(4/L)^m$. By (5.2) with $w_{\min}$ this part contributes $C_jL^{-w_{\min}-m}=C_jL^{-\bar w-1}$. The supremum over $\Phi$ may be taken inside the sums over output entries, since there are finitely many $\alpha$ and each $c_\alpha$ is bounded separately. ∎

### 6.2 The basis

**Theorem 6.2.** *Let the starting level be $N$. For all weights $w$ and levels $s$ with $J_s\ge w$ there are unique insertions $\mathsf B_s^{(w),o}(f)$, linear in $V\in\mathcal V_w$ and in $f$, and matrices $\mathsf Z_s^{(w;w',\gamma)}$, such that $\mathsf B_N^{(w),o}(f)=G_{(\cdot)}f(o)$ and*

```math
L^{-4}\sum_{u\in o}T_s\mathsf B_{s+1}^{(w),u}(f)=\sum_{w'+|\gamma|\le w}\mathsf B_s^{(w'),o}(\rho_s^{|\gamma|}\partial^\gamma f)\,\mathsf Z_s^{(w;w',\gamma)},\qquad P_{w'}\mathsf B_s^{(w),o}(\mathsf m^{[\alpha]}_{o,s})=\delta_{ww'}\delta_{\alpha0}\ \ (w'+|\alpha|\le w), \tag{6.3}
```

*$w'\equiv w$ modulo one. With numbers $K(i)$ chosen before the ratios, uniformly in $s$, $N$, the period and the root,*

```math
\lVert\mathsf B_s^{(w)}\rVert\le K(J_s),\quad\lVert L^w\mathsf Z_s^{(w;w,0)}-H_w\rVert\le L^{-9/10},\quad L^w\lVert\mathsf Z_s^{(w;w',\gamma)}\rVert\le L^{-9/10}\ \ ((w',\gamma)\ne(w,0)) . \tag{6.4}
```

*Here $f$ is tested with $j_w=w-w_{\min}+1$ derivatives.*

*Proof.* Induction on $w$, and for fixed $w$ from $s+1$ to $s$. For $s=N$ use Lemma `lem:fields-stencil` and $\mathsf m^{[\alpha]}_{o}(o)=0$ for $\alpha\ne0$.

*The matrices.* Since $\rho_s^{|\gamma|}\partial^\gamma\mathsf m^{[\alpha]}=\mathsf m^{[\alpha-\gamma]}$ or $0$, the reading $(w',\alpha)$ of the term $(w'',\gamma)$ on the right of (6.3) is $P_{w'}\mathsf B_s^{(w'')}(\mathsf m^{[\alpha-\gamma]})\mathsf Z^{(w;w'',\gamma)}$. It is $\mathsf Z^{(w;w',\alpha)}$ for equal pairs. For different pairs it vanishes unless $\gamma\le\alpha$ and $w'+|\alpha|\gt w''+|\gamma|$. So the readings with $w'+|\alpha|\le w$ determine the matrices in the order of
increasing $w'+|\alpha|$. Only $\mathsf B_s^{(w'')}$ with $w''\lt w$ enter, apart from the prescribed readings of $\mathsf B_s^{(w)}$. All operations commute with the translations of the output lattice and with the lifts of signs at the seams, so the matrices are the same for all roots.

*Their size.* Let $B$ be the left side of (6.3). A monomial $\mathsf m^{[\alpha]}_{o,s}$ is at a child $u$ a combination of $\mathsf m^{[\gamma]}_{u,s+1}$, $\gamma\le\alpha$, with coefficients at most $C_j(4/L)^{|\gamma|}$. For $\gamma\ne0$ the insertion $\mathsf B_{s+1}^{(w),u}(\mathsf m^{[\gamma]})$ has zero readings up to $w-|\gamma|$. By (5.3) with the weight $w-|\gamma|+1\le w$, its image has readings of weights $w'\le w-|\gamma|$ at most $C_jK(j)L^{-(w-|\gamma|+1)-1}$. With the coefficient this is $C_jK(j)L^{-w-2}$. For $\gamma=0$
use (5.3) with $w$. So the readings of $B$ are $L^{-w}H_w+O(C_jK(j)L^{-w-1})$ for $(w,0)$ and $O(C_jK(j)L^{-w-1})$ for the others. The triangular system has a bounded number of equations with coefficients at most $C_jK(J_s)$. So the errors are at most $C_j(K)L^{-w-1}$ with $C_j(K)$ fixed before $L$. For large $L$ this gives the last two bounds. In particular $\lVert(\mathsf Z^{(w;w,0)})^{-1}\rVert\le2L^w\lVert H_w^{-1}\rVert$.

*The norm.* Expand $f$ at $u$ as in Lemma 6.1 with $\bar w=w$. For the constant write $\mathsf B_{s+1}^{(w),u}(1)=G^u_{(\cdot)}+G'$, where $G'$ has zero readings up to $w$. By (5.2) this gives $C_jL^{-w}(1+K(j)/L)$. The other parts give $C_jK(j)L^{-w-1}$. So $L^w\lVert B\rVert\le C_j(1+K(j)/L)$. Solve (6.3) for $\mathsf B_s^{(w)}$. The lower terms use $j_{w'}+|\gamma|\le j_w$ derivatives of $f$ and cost $C_jK(J_s)L^{-9/10}$ after multiplication by $L^w$. Hence
$\lVert\mathsf B_s^{(w)}\rVert\le C^{\ast}_j(1+K(j)/L+K(J_s)L^{-9/10})$. Choose $K(i)\ge4\max(C_i^{\ast},C_{i+1}^{\ast})$ and above the bound for the stencils, and then $L(j)$ large, for both values $J_s\in\lbrace j-1,j\rbrace$. The readings of $\mathsf B_s^{(w)}$ are the prescribed ones by the choice of the matrices. Uniqueness is clear from the construction. ∎

**The lift.** For $q$ labels and a top weight $\bar w\le J_s$ let $\mathcal V=\bigoplus_{w+|\alpha|\le\bar w}\mathcal V_w$ and $\mathsf B_s[v](\Phi)=\sum_{w,\alpha}\mathsf B_s^{(w)}(\rho_s^{|\alpha|}(\partial^\alpha\Phi)^{\rm diag})v_{w,\alpha}$, where $\Phi^{\rm diag}(y)=\Phi(y,\dots,y)$. By (6.3) and the chain rule,

```math
L^{-4}\sum_{u\in o}T_s\mathsf B^u_{s+1}[v]=\mathsf B^o_s[\mathsf Z_sv],\qquad(\mathsf Z_sv)_{w',\alpha}=\sum_{\substack{w,\ \gamma\le\alpha\\w'+|\alpha-\gamma|\le w}}\Bigl(\frac{\rho_{s+1}}{\rho_s}\Bigr)^{|\gamma|}c_{\alpha\gamma}\mathsf Z_s^{(w;w',\pi(\alpha-\gamma))}v_{w,\gamma} , \tag{6.5}
```

with $\pi$ the sum over the labels and combinatorial numbers $c_{\alpha\gamma}$, $c_{\alpha\alpha}=1$. The matrix $\mathcal P\mathsf B_s$ is triangular with unit diagonal. So $\mathsf B_s$ and $(\mathcal P\mathsf B_s)^{-1}$ are bounded by constants fixed before the ratios.

**Theorem 6.3.** *Put $\mathsf L_{s,i}=M_{i,s}^{-4}\mathsf Z_{s-1}^{-1}\cdots\mathsf Z_i^{-1}$ for $i\le s$. Let $\varDelta$ be the difference between two families: one started at a level $T_1\lt N$ with stencils that contain the indicators of level $T_1$, the other at $N$. The unmarked step is the same. Let $\omega_s=M_{s,T_1-1}^{-1/20}$ for $s\lt T_1$. For every $\epsilon\gt0$ and all $i\le s$ with $J_i\ge\bar w$*

```math
\lVert\mathsf L_{s,i}\rVert\le C_\epsilon M_{i,s}^{\bar w-4+\epsilon},\qquad\lVert\varDelta\mathsf L_{s,i}\rVert\le C_\epsilon M_{i,s}^{\bar w-4+\epsilon}\omega_s\ (s\lt T_1),\qquad\lVert\varDelta\mathsf B_s^{(w)}\rVert\le C_j\omega_s , \tag{6.6}
```

*with $C_\epsilon$ independent of $N$, $T_1$ and the period.*

*Proof.* Divide the column $(w,\gamma)$ of $\mathsf Z_s$ by $L^{-w}(\rho_{s+1}/\rho_s)^{|\gamma|}$. By (6.4) the result differs from $\bigoplus H_w$ by at most $C_jL^{-9/10}$. So its inverse is at most $2\cdot2^{C\bar w}$. The inverse of the column factor is at most $L^{w+|\gamma|}\le L^{\bar w}$, by (6.1). So $\lVert L^{-4}\mathsf Z_s^{-1}\rVert\le C_jL^{\bar w-4}\le L^{\bar w-4+1/(100j)}$, if $L(j)^{1/(100j)}$ exceeds the constant $C_j$, which is fixed before $L$. On the levels with $1/(100J_s)\le\epsilon$ the product is at most
$M^{\bar w-4+\epsilon}$. The other levels are finitely many, independently of $N$, and contribute a constant.

*Differences.* At $s=T_1-1$ bound both families separately; $\omega_{T_1-1}=1$. Let $s\lt T_1-1$. All readings of $\varDelta\mathsf B_{s+1}^{(w)}$ through total order $w$ vanish, by (6.3) for both families. Lemma 6.1 gives $L^w\lVert\varDelta B\rVert\le C_jL^{-1}\lVert\varDelta\mathsf B_{s+1}^{(w)}\rVert$, and the readings of $\varDelta B$ have the same bound. Subtract the triangular equations for the two families. The differences of the coefficients are readings of $\varDelta\mathsf B_s^{(w'')}$, $w''\lt w$, and multiply matrices
with the bound $L^{-w-9/10}$. So

```math
\lVert\varDelta\mathsf B_s^{(w)}\rVert+L^w\max\lVert\varDelta\mathsf Z_s^{(w;\cdot)}\rVert\le C_j\Bigl(L^{-1}\lVert\varDelta\mathsf B_{s+1}^{(w)}\rVert+L^{-9/10}\max_{w''\lt w}\lVert\varDelta\mathsf B_s^{(w'')}\rVert\Bigr) . \tag{6.7}
```

Let $\mathsf K(i)\ge2K(i)$. Assume $\lVert\varDelta\mathsf B_{s+1}\rVert\le\mathsf K(j)\omega_{s+1}$. Since $\omega_{s+1}=L^{1/20}\omega_s$, (6.7) gives $\mathsf K(J_s)\omega_s$ if $C_j(L^{-19/20}\mathsf K(j)+L^{-9/10}\mathsf K(J_s))\le\mathsf K(J_s)$, a lower bound for $L(j)$. This proves the last claim of (6.6) and $\lVert L^{-4}\varDelta(\mathsf Z_s^{-1})\rVert\le L^{\bar w-4+1/(100j)}\omega_s$, by $\varDelta(\mathsf Z^{-1})=-\mathsf Z_2^{-1}(\varDelta\mathsf Z)\mathsf Z_1^{-1}$ in the scaled columns. In the product $\mathsf L_{s,i}$ change one factor at a time. The
sum over the position of the changed factor is $\sum_{i\le l\lt s}\omega_l\le\omega_s\sum_{r\ge1}3^{-r/20}$. ∎

---

## 7. Terms that join several insertions

### 7.1 The joint step

Let $I$ be a finite set of labels, $\sigma_i$ parameters with $\sigma_i^2=0$ and the parity of the field $i$, and $\sigma^{I'}$ the ordered product over $I'\subset I$. For every nonempty $I'\subset I$ let $G(I')=\sum_uG^u(I')$ be a family of insertions, one at each root $u$ of level $s+1$, depending linearly on a function $\Phi_{I'}$ of the points $y_i$, $i\in I'$. Put $\lVert G(I')\rVert=\sup_u\lVert G^u(I')\rVert_2$. Perform the step with $\sum_{I'}\sigma^{I'}G(I')$ added to the exponent. A term of the output that contains the
marked terms with roots $u_1,\dots,u_m$ is assigned to the parents of $u_1,\dots,u_m$ with equal shares. The coefficient of $\sigma^I$ is

```math
G_s(I)=\sum_{u}T_sG^u(I)+[\mathcal N_s(G)]_I, \tag{7.1}
```

where $\mathcal N_s$ collects the terms with $m\ge2$ marked terms, $I=I_1\sqcup\dots\sqcup I_m$. The numbers are treated in the same way.

**Lemma 7.1 (tensor products of tests).** *Let $\Lambda_1,\Lambda_2$ be linear functionals of functions of disjoint sets of points, bounded by $c_1,c_2$ on the unit balls of $\lVert\cdot\rVert_{s,Y_1}$, $\lVert\cdot\rVert_{s,Y_2}$. Then $|\Lambda_1\otimes\Lambda_2(\Phi)|\le c_1c_2\lVert\Phi\rVert_{s,Y}$ for boxes $Y\supset Y_1\cup Y_2$.*

*Proof.* Let $\Psi(y'')=\Lambda_1(\Phi(\cdot,y''))$. Fix $m_2$ and $y''$, and choose numbers of modulus one that realize $\sum|\partial''\cdots\partial''\Psi(y'')|=\Lambda_1(\sum\epsilon\,\partial''\cdots\partial''\Phi(\cdot,y''))$, the sum over the sequences of $m_2$ derivatives in the second set. The function in the argument has norm at most $\rho_s^{-m_2}\lVert\Phi\rVert$, because a sequence in the first set followed by one in the second set is one of the sequences allowed for $\Phi$, and is counted once. So $\lVert\Psi\rVert\le c_1\lVert\Phi\rVert$. Apply $\Lambda_2$. ∎

### Theorem 7.2 (joining terms)

For every number $\mathsf p$ of labels and the orders above there is a scale polynomial $p_s$, independent of $N$ and the period, such that for $|I|\le\mathsf p$

```math
\lVert[\mathcal N_s(G)]_I\rVert_A+|\text{number}|\le\sum_{\substack{I=I_1\sqcup\dots\sqcup I_m\\m\ge2}}p_s^{m-1}\prod_{l=1}^m\lVert G(I_l)\rVert . \tag{7.2}
```

There is also a scale polynomial $p_s$, independent of the number of labels, such that for arbitrary finite or infinite sets of labels and radii $\mathsf r_i>0$ the following holds. Let $\gamma=\sup_u\sum_{I'}\mathsf r^{I'}\lVert G^u(I')\rVert_2$, $\mathsf r^{I'}=\prod_{i\in I'}\mathsf r_i$, with evaluated tests. If $p_s\gamma\le1$, then

```math
\sup_o\sum_I\mathsf r^I\bigl(\lVert[\mathcal N_s(G)]^o_I\rVert_A+|\text{number}|\bigr)\le p_s\gamma^2 . \tag{7.3}
```

*Proof.* *Common part.* The marked terms are additional labels of the expansion (I4). Let $\mathsf w(\ell)$ be the cost of a marked label $\ell$ relative to its share in the norm $\lVert G^u(I')\rVert_2$. Slots, derivatives and the output weight cost at most $C'_j(1+b+S)^{C'_j}$, as in 5.2. A derivative of order at most $R$ of a product acts on at most $R$ factors. If the anchor of a direction is moved by a distance $d$, this costs $(1+d)^P$, and $d$ is at most $2b+1$ times the total cover number. So the loss is a polynomial of degree at most $P(R+1)$ in the total cover number and $b$, for any number of factors. It is
paid by a fraction of the exponential weight and a scale polynomial. Different marked terms may share slots. Equal letters give zero, and the pairing count of Lemma 5.3 applies to the whole list. By (0.4), the sum over the marked labels of one type $I'$, all roots included, whose support contains a given site, is at most $p\lVert G(I')\rVert$.

*Proof of (7.2).* Fix the partition and put $\gamma_l=\lVert G(I_l)\rVert$. If one $\gamma_l$ vanishes there is nothing to prove. Multiply the labels of type $l$ by $\lambda_l=\epsilon_{\ast}/(m\gamma_l)$ and all unmarked labels without seed by $\epsilon_{\ast}/g$, with $\epsilon_{\ast}=c(1+b+S)^{-\mathsf M}$. Choose $\mathsf M$ large and $c$ small, depending on items 1–3 of the order of choices. Then the sum $B$ of (0.9) for all labels together satisfies $4\mathsf vB\le\frac12$ in the first connected sum. By Lemma 1.3 of `expansion.md` the
connected sums have hit norm at most $2B\leq 1$. The same holds for the logarithm and for the restoration, after a finite increase of $\mathsf M$. So the sum of the absolute values of all output terms at a given site, with the increased weights, is at most one. Terms rooted at $o$ contain a marked term whose root is one of the $L^4$ children of $o$. So their sum is at most $C_LL^4$ times one. A term of the coefficient in question contains exactly one label of each type $l=1,\dots,m$. Restoring the weights gives the factor $\prod\lambda_l^{-1}=(m/\epsilon_{\ast})^m\prod\gamma_l$. Since $2\le m\le\mathsf p$ and
$m\le2(m-1)$, the total is at most $(C_L\mathsf p^2\epsilon_{\ast}^{-2})^{m-1}\prod\gamma_l$. The tests are treated by Lemma 7.1.

*Proof of (7.3).* Multiply marked labels, with the weights $\mathsf r^{I'}$, by $\epsilon_{\ast}/\gamma$, where $\gamma\le\epsilon_{\ast}$. The sum over all marked labels through a site is at most $p\gamma$, so again the sum over all output terms is at most one after a suitable choice of $\mathsf M$. The terms of $\mathcal N_s$ contain at least two marked labels. Restoring the weights gives at most $C_LL^4(\gamma/\epsilon_{\ast})^2$. ∎

There is no factorial of the number of insertions in (7.3), because the expansion runs over sets of labels, and the order of the children in a tree is paid by $e^{-n}n^q\le q!$ in Lemma 1.3 of `expansion.md`.

*The first step.* At $s+1=N$ the raw stencils carry no indicator. On a flagged site with evaluated tests, only insertions whose test functions are nonzero at one of the at most $(2C+1)^4$ possible stencil positions occur. If the test functions of different groups of labels have disjoint supports and a group has at most $\mathsf p$ labels, then at most $\mathsf p$ insertions occur at each position. Their values cost at most $C(\mathsf p)t_N^{-C\mathsf p}$ per flagged site. The logarithm of this number is $O(\log x_N)$, and a fraction of the gain $S_N^2$ per flagged site pays for it. This bound does not depend on the number of groups.

### 7.2 Use in Theorem `thm:products`

By Lemma 1.2(iv) $p_s\le C_\eta M_{0,s}^\eta$ for every $\eta\gt0$. With $\sum_l(w_{I_l}-4)=w_I-4$ and the bound $\lVert G_{s+1}(I_l)\rVert\le C_\epsilon M_{0,s+1}^{w_{I_l}-4+\epsilon}$ for proper subsets, (7.2) gives $\lVert[\mathcal N_s(G_{s+1})]_I\rVert\le C'_\epsilon M_{0,s}^{w_I-4+2|I|\epsilon}$ for every $\epsilon>0$. This is what the induction in the article uses. The remaining part of that induction uses only Lemma 6.1 and Theorem 6.3. It is written out in `overlap_schedule_products_dec26.md` §§2–4, with (7.2) for its estimate (7), and also
in the proof of `thm:products`. The differences between two starting levels are treated by changing one factor at a time in (7.2).

### Lemma 7.3 (linear bound without subtraction)

For every insertion $\lVert\sum_{u\in o}T_sG^u\rVert_A\le C_jL\sup_u\lVert G^u\rVert_1$.

*Proof.* (5.2) with $w=w_{\min}\ge3$ and $L^4$ children. ∎

### Theorem 7.4 (separated groups)

Let the labels be divided into groups whose test functions have supports at mutual distance at least $2\delta_0\gt0$, with at most $\mathsf p$ labels in each group. Let the arrays be started with single-group insertions, and let the test functions be inserted. There are $c_0\gt0$ and $l_0$, depending on $\delta_0$ and $x$ but not on $N$, the period or the number of groups, such that every nonzero term of level $s\ge l_0$ whose labels meet $m\ge2$ groups has the cover number

```math
n(X)\ge4c_0(m-1)M_{0,s}^{19/20} . \tag{7.4}
```

For a fixed finite set $I$ that meets $m\ge2$ groups, $\lVert G_s(I)\rVert_2+|\text{number}|\le C_I\exp\lbrace-c_0(m-1)M_{0,s}^{19/20}\rbrace$ for all $s$.

*Proof.* A nonzero term depends on the test functions of its labels at points in the blocks below its support $X$, for each of the groups. Choose one such point for each group. Cover $X$ by $n$ balls of radius $b_s$ with connected intersection graph. With all blocks below them they have diameter at most $Cb_sa_s\le C'M_{0,s}^{-19/20}$ in the unit $a_0$, by Lemma 1.2(iv). For $s\ge l_0$ this is less than $\delta_0$, so each ball contains at most one of the $m$ points. A walk along a spanning tree of the balls passes every ball and has length at most $Cn\,b_sa_s$. It visits
$m$ points with mutual distances at least $2\delta_0$. So $Cn\,b_sa_s\ge2\delta_0(m-1)$.

For the second claim use output exponents $A=4$ in (5.2) and (7.2), and pass from exponent $4$ to $2$. This gains $e^{-2n}\le e^{-8c_0(m-1)M^{19/20}_{0,s}}$. By (7.1), Lemma 7.3 and (7.2),

```math
\lVert G_s(I)\rVert_2\le e^{-8c_0(m-1)M_{0,s}^{19/20}}\Bigl(C_jL\lVert G_{s+1}(I)\rVert_2+C_IM_{0,s}^{C_I}\Bigr) ,
```

because proper subsets are bounded by powers of $M_{0,s}$ (Section 7.2). There is no starting term at $N$. For $s\ge l_1(I)$ the prefactors are paid by a part of the exponential, and downward induction gives the claim. The finitely many levels below $l_1(I)$ change the constant. ∎

---

## 8. The two flows

The *overlap theory* is started at level $N$ with (I7). The *comparison theory* has the density $\prod_pW(U_p)\,e^{mB}e^{u\,a^\dagger Ha}\Phi$ with $u=b_N$, see Section 4. Both use the same schedule, block maps, stationary data, thresholds and test momenta. We look for real $m$ and a real bare coupling such that both flows have the same coupling at level $0$ and no mass is left there.

### 8.1 Pairs of the same type

In this section arrays are even and have the lattice and gauge symmetries of the overlap theory. The difference between the numbers of creating and removing slots is any even number. For the overlap theory it is a multiple of four.

At the flat field consider the terms with two creating slots and short support, and sum over translations. The result is a matrix function of the displacement with the symbol $\mathsf a_+(p)$, projected on both sides to $\ker P_s$. At $p=0$ this is the plane $\gamma_5=1$ of spin space. Constant gauge transformations leave the colour matrix $\delta^{ab}$. It is symmetric, and the slots anticommute, so $\mathsf a_+(0)$ is an antisymmetric form on a two-dimensional space, that is, one number. The same holds for two removing slots and the plane $\gamma_5=-1$. A signed permutation of determinant $-1$ changes the sign of $H$, so it exchanges
$P_s$ with $1-P_s$ and the two types of slots. Hence the two numbers determine each other. Let $\mathsf U_s$ be the invariant one-site stencil of this kind,

```math
\mathsf U_s=h_s^{-2}\sum_x\mathrm{ev}\bigl[\text{the two pairs of equal type at }x\bigr],
```

normalized such that its reading $P^{\rm sc}$ is one, where $P^{\rm sc}E$ is $h_s^2$ times the number just described. So $\lVert\mathsf U_s\rVert\le C_j$ and $|P^{\rm sc}E|\le C_j\lVert E\rVert$. $\mathsf U_s$ carries the indicator of its support. At level $N$ let $\mathsf U_N=h_N^{-2}B$ be the raw mass bilinear without indicator, normalized in the same way. Then

```math
e^{mB}=e^{v_N\mathsf U_N},\qquad v_N=m\,h_N^2 .
```

**Lemma 8.1.** *(a) Let $E$ be a regular array with $P^{\rm sc}E=0$. The first derivatives at $p=0$ of the projected symbols of both types vanish.*

*(b) Let $\mathsf J(\zeta)$, $\zeta\in\mathbb Z^4$, be matrices with $\sum_\zeta\mathsf J(\zeta)=0$, $\sum_\zeta\zeta_\mu\mathsf J(\zeta)=0$, and let $\mathsf S_1,\mathsf S_2$ be open ends, or transposed open ends, of (I3). Then $\mathsf J'(Y,Y')=\sum_{x,\zeta}\mathsf S_1(x,Y)\mathsf J(\zeta)\mathsf S_2(x+\zeta,Y')$ satisfies*

```math
\sup_Y\sum_{Y'}(1+|Y-Y'|)^P\lVert\mathsf J'(Y,Y')\rVert\le C_jL^{-1}\sum_\zeta(1+|\zeta|)^P\lVert\mathsf J(\zeta)\rVert . \tag{8.1}
```

*Proof.* (a) The projected symbol satisfies $\mathsf a(p)=Q(p)\mathsf a(p)Q(-p)^T$ with an analytic projection $Q$. Differentiate at $p=0$ and use $\mathsf a(0)=0$. So $\partial_\mu\mathsf a(0)=Q(0)\partial_\mu\mathsf a(0)Q(0)^T$. The inversion of all four axes has determinant one and acts on spinors as $\pm\gamma_5$. On the plane $Q(0)$ this is one sign, which appears twice. So $\partial_\mu\mathsf a(0)=-\partial_\mu\mathsf a(0)$.

(b) Let $(T_\zeta\phi)(x)=\phi(x+\zeta)$ act on the fine variable of $\mathsf S_2$. By hypothesis $T_\zeta$ may be replaced by $T_\zeta-1-\sum_\mu\zeta_\mu(T_{e_\mu}-1)$. For a product $\delta^i$ of $i\le2$ differences and every shift $u$, (0.8) gives

```math
\sup_Y\sum_{Y'}\sum_x(1+|Y-Y'|)^P\lVert\mathsf S_1(x,Y)\rVert\,\lVert(\delta^iT_u\mathsf S_2)(x,Y')\rVert\le C_jL^{\frac52}L^{-\frac32-i}(1+|u|/L)^P .
```

Let $r=|\zeta|_1$. If $r\le L$, write $T_\zeta-1$ as a sum over a path of $r$ steps. After subtraction of the first differences at $0$ each step is a sum of at most $r$ second differences. The cost is $C_jr^2L^{-1}$. If $r\gt L$, estimate the three parts separately, by $C_j\lbrace L(1+r/L)^P+L+r\rbrace\le C_jL^{-1}(1+r)^P$, because $P\ge2$. Sum over $\zeta$. ∎

### 8.2 One step on a larger ball

Let $K(j)$ be numbers and put

```math
W_s=w_s+2^{-(N-s)}\,x_N^{-1}S_N^{K(J_N)} . \tag{8.2}
```

$K(j)$ depends on the constants, ratios and weights with index at most $j+1$. Let the delay contain $S_N^{K(J_N)}\le x_N^{1/8}$. Then, by Lemma 1.2,

```math
w_s\le W_s\le2x_s^{-7/8},\qquad\tfrac12\le\frac{W_{s+1}}{W_s}\le2 . \tag{8.3}
```

An array $E_{s+1}$ of level $s+1\lt N$ has the *short zeros* if the zeros of the overlap flow hold (constants, Hessian on affine potentials, value and slope of the pair of opposite types on short supports, and the two complete readings) and $P^{\rm sc}E_{s+1}=0$.

**Proposition 8.2.** *Let $|\beta_{s+1}-c_{s+1}|\le2r_{s+1}$. Perform the step with the regular array $E_{s+1}+v_{s+1}\mathsf U_{s+1}$ and the exceptional array $K_{s+1}$, where $\lVert E_{s+1}\rVert,\lVert K_{s+1}\rVert\le2W_{s+1}$, $|v_{s+1}|\le2W_{s+1}/L$, and $E_{s+1}$ has the short zeros if $s+1\lt N$. For $s+1=N$ let $\lVert E_N\rVert\le x_N^{-1}S_N^{K_1(J_N)}$ instead. The wave factor $z_s$ and the coupling $\beta_s=\beta_{s+1}+u_{g,s}+u_{f,s}-\Delta_s$ are fitted by the readings of the overlap flow. Let $E'_s$, $K'_s$ be the output and $v'_s=P^{\rm sc}E'_s$. Then*

```math
\begin{gathered}
\lVert E'_s\rVert+\lVert E'_s-v'_s\mathsf U_s\rVert+h_{s+1}^2|z_s|+t_s^2|\Delta_s|\le C_j\bigl(W_s/L+L|v_{s+1}|\bigr),\\
|v'_s-\lambda_sv_{s+1}|\le C_j\bigl(W_s/L+|v_{s+1}|\bigr),\qquad\lambda_s=L\Bigl(\frac{h_s}{h_{s+1}}\Bigr)^2\in[\tfrac L4,L],\\
\lVert K'_s\rVert\le C'_je^{-c'_jS^2}+p\,W_s/t_s\cdot e^{-c'_jS^2} ,
\end{gathered} \tag{8.4}
```

*$E'_s-v'_s\mathsf U_s$ has the short zeros of level $s$, and all output is holomorphic in $(\beta_{s+1},E_{s+1},K_{s+1},v_{s+1})$ and real for real input. $C_j$ is fixed before the ratios.*

*Proof.* Put $\eta=\lVert E_{s+1}\rVert+\lVert K_{s+1}\rVert+C_j|v_{s+1}|\le C_jW_s$. By (8.3) $\eta\le g$ for large $x$. So Theorems 6.3, 6.4 and 7.4 of `expansion.md` apply. (Their parity condition is used only to state that the output has the same property; an even number of slots suffices for the algebra.)

*Terms with more than one small factor.* Terms with one factor from $E_{s+1}+v_{s+1}\mathsf U_{s+1}$ and another small label are at most $p\,g\,\eta$, by Corollary 7.6(ii) there. Terms with a seed are at most $C'_je^{-c'_jS^2}$; those which also contain an input factor have in addition $p\,\eta$. The terms without input are the ones of the overlap flow and are at most $C_jw_s/L$, by (I5). Since $p\,g\,L\le1$, all these are at most $C_jW_s/L$.

*Single terms of $E_{s+1}$, $s+1\lt N$.* We show that they add up to at most $C_j\lVert E_{s+1}\rVert/L$, after summation over the $L^4$ children.

* Cover number at least $\lceil L^{1/3}\rceil$: $C_jL^4L^{-D-2}$, by 5.2.
* With a contracted pair: $C_jL^4L^{-j-3}$, by Lemma 5.3.
* Four or more open slots: $C_jL^4L^{-6}$, by Lemma 5.3.
* No slots: $L^4\bigl(C_jL^{-5}+\text{negligible}\bigr)$, by Proposition 8.3 of `expansion.md` and the short zeros.
* Two open slots, no pair, short support. By 5.3 pass to the common ball and to flat ends. Insert Lemmas 5.4 and 5.5 in the arguments of the coefficient. A gradient is negligible by Lemma 5.6. A curved argument costs $C_jL^{-2}$ and a remainder $C_jL^{-1-P}$. So all terms with at least one argument are at most $L^4\cdot C_jL^{-3}\cdot L^{-2}$. There remains the coefficient at the flat field. Its sum over the anchors is a function $\mathsf J(\zeta)$ of the displacement with $h^2\sum(1+|\zeta|)^P\lVert\mathsf J(\zeta)\rVert\le C_j\lVert E_{s+1}\rVert$, also after convolution with the projections $\mathsf P$. For opposite types value and slope vanish by the short zeros. For equal types the value vanishes by $P^{\rm sc}E_{s+1}=0$ and the slope by Lemma 8.1(a). So (8.1) gives $C_j\lVert E_{s+1}\rVert/L$. (Displacements in $\mathsf J$ from long terms, which are not covered by the short zeros, were estimated in the first item.)

*The first step.* For $s+1=N$ no zeros are available, and all terms with $E_N$ are at most $p\,x_N^{-1}S_N^{K_1(J_N)}$ with a scale polynomial that does not depend on $K(\cdot)$. Since a scale polynomial of index $j$ is at most $S_N^{C'_j}$, choose $K(j)\ge K_1(j)+C'_j+1$. For large $x_N$ the bound is at most $W_{N-1}/L$.

*The stencil.* Apply Theorem 5.1 to the summands of $v_{s+1}\mathsf U_{s+1}$, with $w=3$, $n=0$, $k=2$, for the raw stencil if $s+1=N$. (For $s+1=N$ the exponential $e^{v_N\mathsf U_N}$ is a product of factors $1+v_Nh_N^{-2}Y_iY_{i'}$, since raw letters anticommute and have square zero. They stand to the left of the initial vector, see "Bare words" in §10 of `expansion.md`.) By (5.2) the $L^4$ children give at most $C_jL|v_{s+1}|$. By (5.3) the reading is
$L^4\bigl(L^{-3}(h_s/h_{s+1})^2+O(C_jL^{-4})\bigr)v_{s+1}=\lambda_sv_{s+1}+O(C_j|v_{s+1}|)$.

Hence the output at wave factor zero satisfies $\lVert F(0)\rVert\le C_j\alpha$, $\alpha=W_s/L+L|v_{s+1}|$.

*The fit.* As in Proposition `prop:wavefit` of the article, $\lVert F(z)-F(0)-z\mathcal D\rVert\le p\,g|z|$ for $|z|\le g$, where $\mathcal D$ is a pair of opposite types with reading $-1+O(q)$. The proof there uses only this bound and the bound of $F(0)$. With $\alpha$ in place of $w_s/L$ it gives a unique $z_s$ in the disk of radius $C_j\alpha/h^2$, $h^2|z_s|\le C_j\alpha$ and $\lVert F(z_s)\rVert\le C_j\alpha$. The radii differ from those of the overlap flow by $\alpha L/w_s$, but the disks are nested. The equation is the same. So the solution in the smaller disk is the one in the larger disk. $\mathcal D$ and the stencils that restore the short slope have no
part of equal type, so the reading $v'_s$ changes by at most $p\,g|z_s|\le C_jW_s/L$. The numbers $d_{\rm loc}$, $d_q$ of the coupling fit are second derivatives of the regular array in directions of size $t_s$. So $|\Delta_s|\le C_j\alpha/t_s^2$, and moving $\Delta_sS_{{\rm cl},s}$ costs at most $C_j\alpha$ in the regular norm.
On fields with flagged sites the changes of indicators, and the terms of $\Delta_sS_{{\rm cl},s}$ if the action is not cut off there, have the hit norm $p\,\alpha/t_s\le p\,W_s/t_s\le p\,x_s^{-3/8}$, which is small. Corollary 7.5 of `expansion.md` includes them in $K'_s$ with the gain $e^{-c'_jS^2}$ of the flagged site. This is the last line of (8.4). The norm on level $s$ uses $h_s\le h_{s+1}$. Finally subtract $v'_s\mathsf U_s$. Holomorphy follows from Theorem 6.4 there and from the contraction that defines $z_s$. ∎

### Theorem 8.3 (two flows)

There are $L(j)$, $h(j)$, $\mathsf X(j)$ in the order of choices of Lemma 1.1 such that for large $x$, real $\delta$ with $|\delta|\le r_0/40$, all $N\ge1$ and all periods with $n_0\ge b_0^2$ the following holds. There are real $m$ and $\widetilde\beta_N$ such that the comparison theory has a flow on all levels, with

```math
\widetilde\beta_0=x+\delta,\qquad\widetilde v_0=0,\qquad|\widetilde\beta_l-c_l|\le r_l,\qquad\lVert\widetilde E_l\rVert,\ \lVert\widetilde K_l\rVert,\ L_l|\widetilde v_l|\le W_l\le2x_l^{-7/8} . \tag{8.5}
```

The bare coupling is positive. Let $E_l,K_l,\beta_l,z_l$ be the data of the overlap flow with the same $\delta$. For $0\le l\le N$, and $0\le s\lt N$,

```math
\begin{gathered}
\lVert\widetilde E_l-E_l\rVert+\lVert\widetilde K_l-K_l\rVert+L_l|\widetilde v_l|\le6\,W_l\,2^{-(N-l)},\qquad|\widetilde\beta_l-\beta_l|\le2\,r_l\,2^{-(N-l)},\\
h_{s+1}^2|\widetilde z_s-z_s|\le C_jW_s\,2^{-(N-s)} .
\end{gathered} \tag{8.6}
```

*Proof.* *The map.* Let $\mathfrak X$ be the space of all vectors $X=(E_l,K_l,v_l,\beta_l)$: $E_l,K_l$ for $0\le l\le N$ with the symmetries and, for $l\lt N$, the short zeros (linear conditions), $v_l$ for $1\le l\le N$, and $\beta_l-c_l$ for $0\le l\le N$. For numbers $A_j\ge1$ let $\lVert X\rVert$ be the maximum over $l$ of

```math
\frac{\lVert E_l\rVert}{W_l},\qquad\frac{\lVert K_l\rVert}{W_l},\qquad\frac{A_{J_l}L_l|v_l|}{W_l},\qquad\frac{|\beta_l-c_l|}{r_l} . \tag{8.7}
```

It is complete on a finite torus. With the output of Proposition 8.2 for the input $(E_{s+1},K_{s+1},v_{s+1},\beta_{s+1})$ and $v_0=0$ define $\Phi(X)$ by

```math
\begin{gathered}
E_s^{\rm new}=E'_s-v'_s\mathsf U_s,\qquad K_s^{\rm new}=K'_s,\qquad v_{s+1}^{\rm new}=\lambda_s^{-1}\bigl(v_s-(v'_s-\lambda_sv_{s+1})\bigr),\\
\beta_l^{\rm new}=c_l+\delta+\sum_{s\lt l}\Delta_s ,
\end{gathered} \tag{8.8}
```

for $0\le s\lt N$, and let $E_N^{\rm new},K_N^{\rm new}$ be the starting data of Proposition 4.5 at the coupling $\beta_N$. A fixed point has $v'_s=v_s$ and $\beta_s=\beta_{s+1}+u_{g,s}+u_{f,s}-\Delta_s$. So it is a flow: the steps are consecutive integrals of one density.

*Bounds for $\lVert X\rVert\le2$.* Then $|v_{s+1}|\le2W_{s+1}/L$ and Proposition 8.2 applies. With $j=J_{s+1}$, $i=J_s$ and (8.3):

* $\lVert E_s^{\rm new}\rVert/W_s\le C_j\bigl(\frac1L+\frac4{A_j}\bigr)$, and $\lVert K_s^{\rm new}\rVert/W_s\le\frac1{256}$ for large $x$, since $W_s\ge w_s$. The starting data have norm at most $\frac1{256}W_N$, by the choice of $K(J_N)$.
* For $s\ge1$

```math
\frac{A_jL|v_{s+1}^{\rm new}|}{W_{s+1}}\le4A_j\Bigl(\frac{2W_s}{A_iL_sW_{s+1}}+\frac{C_jW_s}{LW_{s+1}}+\frac{2C_j}{A_jL}\Bigr)\le\frac{16A_j}{A_iL_s}+\frac{8C_j(A_j+1)}L ,
```

and for $s=0$ the first term is absent.

* $|\Delta_s|\le C_jW_s/t_s^2$. Here $w_s/t_s^2\le S_s^{-1}$ and $2^{-(N-s)}x_N^{-7/8}t_s^{-2}\le2^{-(N-s)}x_s^{1/8}$. With $C_j\le(\log x_s)^{1/100}$ the first part is at most $d_s\le\frac1{200}(r_{s+1}-r_s)$, by the proof of Lemma 1.2(iii). With $C_j\le x_s^{1/8}$ the sum over $s\lt l$ of the second parts is at most $2^{-(N-l)}x_l^{1/4}$. So for large $x$

```math
\sum_{s\lt l}|\Delta_s|\le\tfrac1{200}(r_l-r_0)+2^{-(N-l)}x_l^{1/4}\le\tfrac1{64}r_l . \tag{8.9}
```

Choose first $A_j$ with $4C_j/A_j\lt\frac1{256}$. Then choose the ratios with $C_i/L(i)$, $16\max(A_i,A_{i+1})/(A_iL(i))$ and $8C_i(A_i+1)/L(i)$ all below $\frac1{256}$. This is possible because the $C_j$ in (8.4) do not depend on the ratios, and it only gives lower bounds for $L(i)$. All coordinates of $\Phi(X)$ are then at most $\frac1{64}$, apart from the constant shift $\delta/r_l$, which is at most $\frac1{40}$.

*Contraction.* $\Phi$ is holomorphic on $\lVert X\rVert\lt2$. By Cauchy's estimate on complex lines through a point of the closed unit ball its derivative there is at most $\frac1{64}$. So $\Phi$ maps the unit ball into itself and has exactly one fixed point there. The iteration from $E=K=v=0$, $\beta=c$ is real. So $m=\widetilde v_N/h_N^2$ and $\widetilde\beta_N$ are real, and $\widetilde\beta_N\ge c_N-r_N\gt0$ is large. This proves (8.5).

*Comparison.* Let $\Phi^{\rm ov}$ be the same map with the starting data (I7) in place of those of Proposition 4.5. The overlap flow with $v_l=0$ is a fixed point of $\Phi^{\rm ov}$: all its arrays have charge zero modulo four, so $v'_s=0$. It lies in the unit ball, by (I5) and Theorem 2.1. $\Phi$ and $\Phi^{\rm ov}$ differ only in the components $E_N,K_N$. Let $e_l$ be the maximum over the coordinates (8.7) of level $l$ for the difference of the two fixed points, and $\mathsf D=\max_l2^{N-l}e_l$. We estimate the coordinates at level $l$.

* $E_N,K_N$: at most $2$, trivially.
* $E_s,K_s$, $s\lt N$: they depend on the data of level $s+1$. So $2^{N-s}\cdot\frac1{64}e_{s+1}\le\frac1{32}\mathsf D$.
* $v_{s+1}$: depends on $v_s$ and the data of level $s+1$. So $2^{N-s-1}\frac1{64}\max(e_s,e_{s+1})\le\frac1{64}\mathsf D$.
* $\beta_l$: the bounds of $\Delta_s$ in (8.9) on the ball of radius two, times $e_{s+1}$, bound the differences of $\Delta_s$. For $s+1\le l$ we have $2^{N-l}e_{s+1}\le\mathsf D$. So the contribution is at most $\frac1{64}\mathsf D$.

Hence $\mathsf D\le\max(2,\frac1{32}\mathsf D)$, so $\mathsf D\le2$. This is the first line of (8.6). For the second line apply Cauchy's estimate to $h^2z_s$, which is bounded by $C_jW_s$ on the ball of radius two. ∎

The weights $2^{N-l}$ grow in the direction in which the irrelevant part is computed, and the relevant coordinates are computed in the opposite direction, where the weight helps. This is why one inequality controls both.

### Corollary 8.4 (densities; `lem:limits-two`)

Let $f_s=e^{-u_s}\mathcal A_s$ and $\widetilde f_s$ be the densities of the two theories at level $s$ without the extracted numbers. There is a number $C_s$, depending on $s$ and $x$ but not on $N$ or the period, with

```math
\lVert f_s\rVert_\infty+\lVert\widetilde f_s\rVert_\infty\le e^{C_sV_s},\qquad\lVert f_s-\widetilde f_s\rVert_\infty\le2^{-(N-s)}e^{C_sV_s} . \tag{8.10}
```

If $e^{-u_s}\mathcal Z\ge e^{-C_sV_s}$, then for $2^{-(N-s)}\le\frac12e^{-2C_sV_s}$ the comparison theory has $\widetilde{\mathcal Z}\gt0$ and

```math
\Bigl\lVert\frac{\mathcal A_s}{\mathcal Z}-\frac{\widetilde{\mathcal A}_s}{\widetilde{\mathcal Z}}\Bigr\rVert_\infty\le2^{-(N-s)}e^{6C_sV_s} . \tag{8.11}
```

*Proof.* After projection all operators have norm at most one. The reference state $v_s(U_{\ast})$ is common to both theories and has norm at most $e^{C_sV_s}$. The classical and loop action are at most $C_sV_s$. The regular exponent has operator norm at most $\lVert E_s\rVert V_s$, and $\sum\prod|K_s|\le e^{\lVert K_s\rVert V_s}$. This gives the first bound. In the difference change one factor at a time: the coupling in front of $S_{{\rm cl},s}$, one regular term, one term of the packing, or the pair $\widetilde v_s\mathsf U_s$. By (8.6) each change costs at most $C_sV_s2^{-(N-s)}$.
Increase $C_s$.

The integrals of $\langle\Omega_+,f_s\rangle$ and $\langle\Omega_+,\widetilde f_s\rangle$ are $\mathsf z=e^{-u_s}\mathcal Z$ and $\widetilde{\mathsf z}=e^{-\widetilde u_s}\widetilde{\mathcal Z}$. They differ by at most $2^{-(N-s)}e^{C_sV_s}\le\frac12e^{-C_sV_s}\le\frac12\mathsf z$, so $\widetilde{\mathsf z}\ge\frac12\mathsf z\gt0$. Finally $\frac{f_s}{\mathsf z}-\frac{\widetilde f_s}{\widetilde{\mathsf z}}=\frac{f_s-\widetilde f_s}{\mathsf z}+\widetilde f_s\frac{\widetilde{\mathsf z}-\mathsf z}{\mathsf z\widetilde{\mathsf z}}$ is at most $2^{-(N-s)}(e^{2C_sV_s}+2e^{4C_sV_s})$. Increase $C_s$ once more, so that $3\le e^{2C_sV_s}$. ∎

*On the formulation of the lemma in the article.* The arrays, couplings and wave factors differ by at most $C2^{-(N-s)}$ in the units of level $s$, with an absolute $C$, by (8.6). For the densities as functions of $U$ the constant is $e^{C_sV_s}$. It depends on the level and on the period. The proof of `prop:limits-approx` uses exactly this, at fixed level and period.

---

## 9. Words in all cells of a torus

### Theorem 9.1 (`lem:limits-filled`)

Let the torus of period $\mathsf d$ be divided into $n_{\rm c}^4$ cells of side $\ell$, $\ell_{\min}\le\ell\le\ell_{\max}$, with faces halfway between sites of all levels. Let every cell $c$ contain a word $A_c$ of at most $\mathsf p$ renormalized fields of dimension at most $\Delta$, with test functions of $C^{q+1}$-norm at most one and support at distance at least $\delta_0\gt0$ from the faces. Assume $e^{-u_0}\mathcal Z\ge e^{-C_{\rm v}V_0}$ with a constant $C_{\rm v}$ that does not depend on $N$ or $\mathsf d$, for $N\ge N(\mathsf d)$. Then

```math
\Bigl|\omega_{\mathsf d,N}\Bigl(\prod_cA_c\Bigr)\Bigr|\le C^{\,n_{\rm c}^4}\qquad(N\ge N'(\mathsf d)),
```

with $C$ depending on $\mathsf p,\Delta,\delta_0,\ell_{\min},\ell_{\max},x,C_{\rm v}$, not on $\mathsf d$ or $N$. The same bound holds for the limit $\omega_{\mathsf d}$.

*Proof.* Call the labels of one cell a *group*. The supports of different groups have distance at least $2\delta_0$. By (a), (b) of `thm:products` the counterterms and the subtracted numbers join only labels of one group, and the prescription for a group does not depend on the other groups. So the arrays $G_l(I)$, evaluated at the test functions, obey (7.1) for all sets $I$ of labels, and a set that meets two groups has no starting term at $N$.

*Radii.* Put $\delta=\frac1{40\mathsf p}$, $\kappa_{\ast}=\max(\Delta-4,0)+4\delta$ and $\mathsf r_l=r_{\ast}M_{0,\max(l,l_0)}^{-\kappa_{\ast}}$ with $0\lt r_{\ast}\le1$. The numbers $l_0$ and then $r_{\ast}$ are chosen below, independently of $\mathsf d$ and $N$. Let

```math
g_l=\sup_o\sum_{I\ \text{in one group}}\mathsf r_l^{|I|}\lVert G_l^o(I)\rVert_2,\qquad q_l=\sup_o\sum_{I\ \text{in at least two groups}}\mathsf r_l^{|I|}\lVert G_l^o(I)\rVert_2 .
```

*One group.* Use (`eq:fields-pb`) in the norm with exponent $3$ and with $\epsilon=(2|I|-1)\delta$. Since

```math
w_I-4+(2|I|-1)\delta\le|I|\bigl(\max(\Delta-4,0)+2\delta\bigr)=|I|(\kappa_{\ast}-2\delta) ,
```

the term of $I$ is at most $C r_{\ast}M_{0,l}^{-2\delta}$ for $l\ge l_0$. A nonzero term at $o$ with cover number $n$ reads a test function at distance at most $C(1+n)b_la_l\le C'(1+n)$ from $o$. So at most $C_\ell(1+n)^4$ cells contribute, with at most $2^{\mathsf p}$ sets each. The spare exponent pays this number. Hence

```math
g_l\le C_1r_{\ast}M_{0,l}^{-2\delta}\quad(l\ge l_0),\qquad g_l\le C_{l_0}r_{\ast}\quad(l\lt l_0) . \tag{9.1}
```

The finitely many levels below the reference levels $r_I$ only change the constants.

*Several groups.* We use (7.1) with the radii $\mathsf r_{l+1}$ and with output exponent $4$. By Lemma 7.3 the linear part is at most $C_jLq_{l+1}$, and by (7.3) the joining part is at most $p_l(g_{l+1}+q_{l+1})^2$, if $p_l(g_{l+1}+q_{l+1})\le1$. Passing to the exponent $2$ gains $e^{-2n}\le e^{-8c_0(m-1)M_{0,l}^{19/20}}$ for a set that meets $m$ groups, by (7.4). Passing to the radius $\mathsf r_l$ costs $L^{\kappa_{\ast}|I|}\le L^{2\kappa_{\ast}\mathsf p(m-1)}$, since $|I|\le\mathsf pm\le2\mathsf p(m-1)$. So for $l\ge l_0$, with $j=J_{l+1}$, $L=L_{l+1}$,

```math
q_l\le\sup_{m\ge2}\Bigl\lbrace L^{2\kappa_{\ast}\mathsf p(m-1)}e^{-8c_0(m-1)M_{0,l}^{19/20}}\Bigr\rbrace\Bigl(C_jL\,q_{l+1}+p_l(g_{l+1}+q_{l+1})^2\Bigr) . \tag{9.2}
```

By Lemma 1.2(iv) there is $l_0$, depending on $\kappa_{\ast},\mathsf p,\delta_0$ and $x$ only, such that the claims of Theorem 7.4 hold for $l\ge l_0$ and

```math
2\kappa_{\ast}\mathsf p\log M_{0,l+1}+\log\bigl(4(1+C_jL)\bigr)\le7c_0M_{0,l}^{19/20}\qquad(l\ge l_0) . \tag{9.3}
```

Then the supremum in (9.2) is at most $\frac{1}{4(1+C_jL)}e^{-c_0M_{0,l}^{19/20}}$. We claim

```math
q_l\le C_1r_{\ast}e^{-c_0M_{0,l}^{19/20}}\quad(l\ge l_0),\qquad q_l\le C_{l_0}r_{\ast}\quad(l\lt l_0) . \tag{9.4}
```

$q_N=0$. If the claim holds at $l+1$, then $p_l(g_{l+1}+q_{l+1})\le2C_1r_{\ast}\,p_l\,\bigl(M_{0,l}^{-2\delta}+e^{-c_0M_{0,l}^{19/20}}\bigr)\le C_2r_{\ast}$, because $p_l\le C_\delta M_{0,l}^\delta$. Let $r_{\ast}$ be so small that this is at most $\frac12$. The second bracket in (9.2) is then at most $C_1r_{\ast}C_jL+\frac12\cdot2C_1r_{\ast}\le C_1r_{\ast}(1+C_jL)$, and (9.4) follows at $l$. For the finitely many $l\lt l_0$ the radius does not change. The same recursion without the first factor gives new constants, after a decrease of $r_{\ast}$ that keeps the smallness condition. Neither $l_0$ nor $r_{\ast}$ depends on the number of groups.

*First step.* At $l+1=N$ the insertions are raw stencils. At each position at most the labels of one group are active, so the last paragraph of 7.1 applies with $\mathsf p$ labels, for $N$ with $x_N\ge\mathsf X$. The factor per flagged site does not depend on the number of groups.

*Numbers.* Estimate all numbers with the radius $\mathsf r_{l_0}$ for each label. For a set that meets $m\ge2$ groups go directly from $\mathsf r_{l+1}$ to $\mathsf r_{l_0}$ in (9.2). The cost $M_{l_0,l+1}^{2\kappa_{\ast}\mathsf p(m-1)}$ is covered by (9.3). So these numbers sum to at most

```math
C\sum_{l\lt l_0}V_l+C\sum_{l\ge l_0}V_le^{-c_0M_{0,l}^{19/20}}\le C_3V_0,\qquad V_l=V_0M_{0,l}^4 .
```

For a set in one group the sum over all levels and sites of the numbers that remain after the subtraction of `sec:fields-products` is at most a constant, by the estimate given there. It is invariant under translations by $a_0$, so the constant is the same for all cells. There are at most $2^{\mathsf p}n_{\rm c}^4$ such sets.

*Conclusion.* The numerator of $\omega_{\mathsf d,N}(\prod A_c)$ is the coefficient of $\prod_i\sigma_i$, over all labels, in the integral of $\langle\Omega_+,\cdot\rangle$ over the density at level $0$ with the marked arrays in its exponent. Replace all coefficients by their absolute values. A coefficient of a power series with nonnegative coefficients is at most $\mathsf r^{-(\text{number of labels})}$ times its value at $\sigma_i=\mathsf r$. The numerator, divided by $e^{u_0}$, is therefore at most

```math
\mathsf r_{l_0}^{-\mathsf p\,n_{\rm c}^4}\ \exp\Bigl\lbrace C_4V_0+(g_0+q_0)V_0+C_3V_0+C\,n_{\rm c}^4\Bigr\rbrace ,
```

where $e^{C_4V_0}$ bounds the density without marks, see Lemma 3.1 and (8.10). Terms of the packing are estimated by dropping the condition of disjoint supports, as there. Divide by $e^{-u_0}\mathcal Z\ge e^{-C_{\rm v}V_0}$, and use $V_0=(\ell/a_0)^4n_{\rm c}^4$. ∎

The number of labels enters only through the factor $\mathsf r_{l_0}^{-1}$ per label. This is where it matters that (7.3) has no factorial, and that $l_0$ is fixed before the period.

### 9.2 Order of the limits

$N'(\mathsf d)$ is not uniform in $\mathsf d$. The lemma is applied after $N\to\infty$ at fixed $\mathsf d$, and only then $\mathsf d\to\infty$.

### 9.3 Numerical checks

The following identities and elementary bounds were tested with small programs. They support the algebra. They do not test the estimates of the expansion.

* Proposition 4.1: $\lVert e^{u\,a^\dagger Ha}\Phi\rVert$ on a small random paired space agrees with the product formula to $10^{-4}$ or better, and $\mathrm{Tr}H=0$.
* Proposition 4.2: on four time sites with one colour and one spatial momentum the matrices $\widetilde{\mathcal Z}((\vartheta F_i)F_l)$ of random even and odd words are Hermitian to $10^{-16}$ and positive for $(u,m)=(0.7,0)$ and $(0.7,0.4)$, with the antiperiodic sign. With the periodic sign there are negative eigenvalues.
* Lemma 3.2: for the free overlap the least singular value times $n$ is between $3.15$ and $3.24$ for $n=8,\dots,32$, and the mean of $\lVert\mathsf X\rVert^2$ stays between $0.125$ and $0.130$.
* Lemma 3.4, Theorem 3.6: the constants $\theta=0.2876$, $\frac{17}{64}\gt\frac14$, $\frac54$.
* Lemma 5.5 for polynomials of degree one to three, and the Newton remainder of Lemma 5.4 for $P=4$, $L=9,\dots,243$.
* Theorem 8.3: the recursion of the comparison in a model with one irrelevant and one relevant number per level gives $\max2^{N-l}e_l=1$.

---

## 10. Where the citations are treated

The table lists every citation of §§122, 123, 125–127 and of §48 of the outside manuscript in the notes. "Not used" means that the number occurs in the note, but no step of the argument needs it.

| note | cited | what is used | where it is proved now |
|---|---|---|---|
| `occupied_trajectory`, `order_normalization` | §122.1, (122.1)–(122.3) | existence, uniqueness and slope of the trajectory | Theorem 2.1; also §2 of `occupied_trajectory` itself |
| `occupied_running` | Prop. 122.1, (122.6)–(122.7) | the sum of the gauge increments $u_{g,s}$ is $-\ell_0\log M$ up to a bounded error | not here; `proofs/gauge/loop.md`, see Section 11, item 1 |
| `order_kernels` | (122.6)–(122.7) | the same for a growing index | as above |
| `schedule_stationary` | §122.2 | the same for the schedule | as above |
| `cubic_rotations` | §122.2 | the same constants, by reference | as above |
| `division_small` | §123 | lower bound on small tori | Lemmas 3.1, 3.2; the note gives its own proof in the same form |
| `division_periods` | (123.2), (123.5)–(123.7) | comparison of two histories, three lines, induction over the periods | Lemmas 3.3, 3.4, Proposition 3.5 |
| `division_target` | (123.7) | one target for infinitely many periods | Theorem 3.6, Corollary 3.7 |
| `gram_heat` | §125.1 | the heat state, its locality, the starting data | Propositions 4.1, 4.3–4.5 |
| `gram_plane` | (125.1)–(125.4), Lemma 125.1 | positivity of the comparison integral | Proposition 4.2; also `gram_plane` §§1–3 |
| `gram_trajectory` | (125.5) | not used (contrast to another prescription) | – |
| `schedule_columns` | (126.4)–(126.17) | one insertion in one step: rows, Taylor remainders, readings | Theorem 5.1; for (126.6) Theorem 2 of `proofs/gauge/linear-flow.md` |
| `order_marks` | (126.6), (126.13), (126.17) | the same, for several slots and derivatives | Lemmas 5.3–5.7 |
| `order_marks` | (126.22)–(126.25) | terms that join insertions, also at coinciding positions | Theorem 7.2 |
| `order_marks` | (127.1)–(127.4) | cited in the header only, no use found | – |
| `full_action_covariance`, `full_action_lorentz` | (126.22)–(126.25) | exact step with several insertions, joining terms | (7.1), Theorem 7.2; exactness: Theorem 10.2 of `proofs/gauge/expansion.md` |
| `schedule_stationary`, `schedule_step` | §48 | order of the choices of constants | Lemmas 1.1, 1.2 |

Statements that the notes prove themselves, and that we only use:

| statement | note |
|---|---|
| growth bounds for products and the difference of two starting levels | `schedule_products` §§2–4, from Lemma 6.1, Theorems 6.3 and 7.2 |
| subtraction of numbers and its locality | `schedule_products` §4 |
| positivity after insertion of words at a retained level | `schedule_reflection` §5, from Proposition 4.2 and Corollary 8.4 |

The headers of `schedule_limits`, `schedule_reflection`, `schedule_products` and `schedule_columns` also cite earlier sections of the outside manuscript (§§7.1, 8, 13, 16.1, 118–120). These belong to the block map, the kernels, the first density and the gluino calculus. They are not treated here.

---

## 11. Open points

1. **One-loop sum of the gauge field.** The bound $|\sum_{s\le i\lt s+m}u_{g,i}+\ell_0\log M_{s,s+m}|\le C$ uniformly in $m$ is Corollary 1 of `proofs/gauge/loop.md`. Below the first level it uses the hypothesis (J) there, a bound of the higher terms of the classical action. Theorem 2.1 does not need the sum, since it holds for arbitrary centres $c_s$. But the whole construction uses that $c_s$ stays close to $x_s$, for instance in the hypothesis $\frac y2\le\mathrm{Re}\,\beta\le2y$ of one step.

2. **The inputs (I1)–(I7).** All theorems here are proved from these inputs. (I1) is Theorem 2 of `linear-flow.md`. (I4) and (I7) are Theorems 6.2–7.4, 9.1 of `expansion.md`. (I2) combines Theorem B of `predictor.md` with Propositions 4.5 and 8.1 of `expansion.md`. The gap of the fluctuation form and the bounds of its derivatives are Theorem 1 of `fluctuation.md`. The energy bound near large plaquettes is Theorem 5 of `rough.md`. These proofs assume the local form of the classical action at lower levels ((J′) of `rough.md`, (A) of `expansion.md`) , and through it the stationary rows of the gluino ((G2) of `filled-states.md`). The kernel bounds of the gluino in a curved field ((G) of `expansion.md`) are proved in `kernels.md`. (I6) is Lemma 5.2 of `expansion.md` together with the notes `occupied_rotation`, `occupied_regions`.

3. **Order of derivatives in (I2).** Section 5 needs (0.6) with the interpolation bounds (0.5) up to order $P=J_s-2$. `predictor.md` states the splitting of the main term to second order only. We use the kernel bounds of `linear-flow.md` for the higher orders and only the error estimate from `predictor.md`. The two documents use the same map $\mathsf A_0$, so this is consistent, but the combined statement is written down only in (I2).

4. **Lower bound of the partition function for the growing schedule.** Proved in Section 3 from (I1)–(I7), by an induction over the schedules $\mathcal S^{(m)}$. No comparison with a history of constant index is used. The notes `schedule_common` and `schedule_ratio` contain such a comparison. It is needed only if one wants to know that a history of constant index and the growing one describe the same bare theory.

5. **Contraction for the short scalars.** Proposition 8.2 uses Proposition 8.3 of `expansion.md` for terms without slots, and the fits of the article (`prop:wavefit`, `prop:couplingfit`) with a larger right side. We checked that the proofs in the article use only the bounds (8.4) provides. The bookkeeping of indicators in the coupling fit is that of the note `occupied_reset` §§2–3.

6. **Test functions with numbers.** The bound of the remaining numbers of one group in Theorem 9.1 is quoted from the article, section `sec:fields-products`, and `schedule_products` §4.
