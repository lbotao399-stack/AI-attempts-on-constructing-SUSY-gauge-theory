# W6. Coupled reset on arbitrary parameter sets and its insertion into two-parameter shooting

Work package W6, Issue #120, route W-Oct (`n1/research/october_recovery_20261125/ROUTE.md`, note 14 `14_coupled_shooting.md` in the same directory). Author: Claude Code (Anthropic); independent AI review: §8. No milestone change is requested.

Pointers: `S/` = `submissions/openai-20261028/submission/` of `yang-mills-group/YM@b379615` (read only). `N14` = note 14 (Theorem S, Corollary S2, Lemmas M, R). Quoted without proof: (B) Brouwer's fixed point theorem on a closed Euclidean ball; Poincaré–Miranda (N14 Lemma 1.2, proved there from (B)).

## 0. The October scalar reset

FORMAL (`S/YM/UVNext/COUPLING_RESET/Root.lean:27-31`). For $s,t\subseteq\mathbb R$, $\mu\in\mathbb R$, $F:\mathbb R\times\mathbb R\to\mathbb R$, `Response s t μ F` means
$$0<\mu;\qquad \forall x\in s\ \forall a\le b\in t:\ \mu(b-a)\le F(x,b)-F(x,a);\qquad F(x,\cdot)\ \text{continuous on }t;\qquad x\mapsto F(x,a)\ \text{continuous on }s .$$
FORMAL (`Root.lean:42-83`): `inverse` $|b-a|\le|F(x,b)-F(x,a)|/\mu$; `posterior` $|d(x)-a|\le|F(x,a)|/\mu$ for a zero $d$; `continuous` (a zero map $d$ is continuous on $s$); `solve` (zeros from brackets by the intermediate value theorem); `balance_solve` ($0\le r$, $t=[-r,r]$, $|F(x,0)|\le\mu r$ $\Rightarrow$ a continuous zero map exists).
FORMAL (`S/YM/UVNext/COUPLING_RESET/Reset.lean:64-65`): the residual is
$$F(x,d)=(\mathrm{base}(x)+d)\,\mathrm{leg}(V)+\mathrm{background}(V)+\mathrm{add}(V,x,d)-\big(\log H(x,\mathbf 1)-\log H(x,V)\big),$$
$H(x,\cdot)$ the pushed density, $V$ a flag-free probe; `response` (`Reset.lean:131-140`) gives `Response` for any $\mu>0$ with $-(\mathrm{leg}(V)-\mu)(b-a)\le\mathrm{add}(V,x,b)-\mathrm{add}(V,x,a)$; the value $\mu=\mathrm{leg}(V)/2$ is fixed in `Income.paidResponse` (`Advance.lean:121-137`). `correct`, `advance` (`S/YM/UVNext/COUPLING_RESET/Advance.lean:157-178`) use `balance_solve` on `window = Icc (-width) width`.

DERIVED. The proofs of `inverse`, `posterior`, `continuous` use of the parameter only $\mathcal N[s]x$ (`self_mem_nhdsWithin`, `Root.lean:56`); the parameter type $\mathbb R$ enters no estimate.

## 1. Strongly monotone reset with $n$ unknowns on an arbitrary parameter space

Data. $X$ a topological space; $n\ge1$; weights $w\in(0,\infty)^n$, $\langle u,v\rangle_w=\sum_iw_iu_iv_i$, $|u|_w=\langle u,u\rangle_w^{1/2}$; $T\subseteq\mathbb R^n$; $F:X\times T\to\mathbb R^n$.

**Definition 1.1.** $\mathrm{Response}_n(X,T,w,\mu,F)$:
- (R1) $\mu>0$;
- (R2) $\langle F(x,b)-F(x,a),\,b-a\rangle_w\ge\mu|b-a|_w^2$ for all $x\in X$, $a,b\in T$;
- (R3) $F(x,\cdot)$ continuous on $T$ for every $x$;
- (R4) $x\mapsto F(x,a)$ continuous on $X$ for every $a\in T$.

For $n=1$, $w=1$, $X=s\subseteq\mathbb R$: (R2) $\iff$ the October `gain` (divide by $b-a>0$; for $a>b$ exchange $a,b$).

**Lemma 1.2 (inverse).** (R2) $\Rightarrow|b-a|_w\le|F(x,b)-F(x,a)|_w/\mu$.

*Proof.* $\mu|b-a|_w^2\le\langle F(x,b)-F(x,a),b-a\rangle_w\le|F(x,b)-F(x,a)|_w|b-a|_w$. $\square$

**Lemma 1.3 (posterior, uniqueness).** If $d:X\to T$, $F(x,d(x))=0$: $|d(x)-a|_w\le|F(x,a)|_w/\mu$ for all $a\in T$. For each $x$ there is at most one zero in $T$.

*Proof.* Lemma 1.2 with $b=d(x)$. Two zeros $b,b'$: $|b-b'|_w\le0$. $\square$

**Lemma 1.4 (continuity, modulus).** Under (R2), (R4), every zero map $d$ is continuous on $X$, and $|d(y)-d(x)|_w\le|F(y,d(x))-F(x,d(x))|_w/\mu$.

*Proof.* Lemma 1.3 at $y$ with $a=d(x)$, and $F(x,d(x))=0$; the right side tends to $0$ as $y\to x$ by (R4). $\square$

**Lemma 1.5 (acute angle).** $B=\lbrace d:|d|_w\le r\rbrace$, $r>0$, $G:B\to\mathbb R^n$ continuous, $\langle G(d),d\rangle_w\ge0$ for $|d|_w=r$. Then $G$ has a zero in $B$.

*Proof.* $\phi(d)=(\sqrt{w_i}\,d_i)_i$ maps $B$ homeomorphically onto the Euclidean ball of radius $r$, so (B) applies to $B$. If $G$ has no zero, $h(d)=-rG(d)/|G(d)|_w$ is continuous $B\to\partial B\subseteq B$ and has a fixed point $d_\ast$; then $|d_\ast|_w=r$ and $\langle G(d_\ast),d_\ast\rangle_w=-r|G(d_\ast)|_w<0$. $\square$

($n=1$: the intermediate value theorem; (B) is not needed.)

**Theorem 1.6 (balance solve).** $T=\lbrace|d|_w\le r\rbrace$, $r>0$, $\mathrm{Response}_n(X,T,w,\mu,F)$, and
$$|F(x,0)|_w\le\mu r\qquad(x\in X).$$
Then there is exactly one map $d:X\to T$ with $F(x,d(x))=0$; it is continuous, $|d(x)|_w\le|F(x,0)|_w/\mu$, and the modulus of Lemma 1.4 holds.

*Proof.* For $|d|_w=r$: $\langle F(x,d),d\rangle_w=\langle F(x,d)-F(x,0),d\rangle_w+\langle F(x,0),d\rangle_w\ge\mu r^2-\mu r\cdot r=0$. Lemma 1.5 for $G=F(x,\cdot)$ (continuous by (R3)) gives a zero for every $x$; uniqueness and the bound: Lemma 1.3 with $a=0$; continuity: Lemma 1.4. No choice principle beyond the definition of $d(x)$ as the unique zero is used. $\square$

For $n=1$, $w=1$, $X=s$ and $r>0$ this is `Response.balance_solve` (`Root.lean:80-83`) with uniqueness and the bound $|d(x)|\le|F(x,0)|/\mu$ added; the October case $r=0$ is trivial ($d\equiv0$).

## 2. Two unknowns from componentwise gains

Box $T=[-r_1,r_1]\times[-r_2,r_2]$, $r_i>0$, $F=(F^1,F^2):X\times T\to\mathbb R^2$; $\lbrace i,j\rbrace=\lbrace1,2\rbrace$.

Hypotheses, for all $x\in X$:
- (G) own gain: $a,b\in T$, $a_j=b_j$ $\Rightarrow$ $(F^i(x,b)-F^i(x,a))(b_i-a_i)\ge\mu_i(b_i-a_i)^2$, $\mu_i>0$;
- (L) cross Lipschitz: $a,b\in T$, $a_i=b_i$ $\Rightarrow$ $|F^i(x,b)-F^i(x,a)|\le\varepsilon_{ij}|b_j-a_j|$, $\varepsilon_{ij}\ge0$;
- (C) $F(x,\cdot)$ continuous on $T$; $x\mapsto F(x,a)$ continuous on $X$ for every $a\in T$;
- (K) $\varepsilon_{12}\varepsilon_{21}<\mu_1\mu_2$;
- (Br) $|F^i(x,0)|+\varepsilon_{ij}r_j\le\mu_ir_i$.

**Lemma 2.1 (weighted strong monotonicity).** Under (G), (L), for $w=(\varrho^2,1)$, $\varrho>0$, and
$$\kappa(\varrho)=\tfrac12\big(\varrho\,\varepsilon_{12}+\varepsilon_{21}/\varrho\big),\qquad\mu_w(\varrho)=\tfrac{\mu_1+\mu_2}2-\sqrt{\big(\tfrac{\mu_1-\mu_2}2\big)^2+\kappa(\varrho)^2},$$
(R2) holds on $T$ with $\mu=\mu_w(\varrho)$. Under (K), $\mu_w(\varrho)>0$ for $\varrho=\sqrt{\varepsilon_{21}/\varepsilon_{12}}$ if $\varepsilon_{12}\varepsilon_{21}>0$ (then $\kappa=\sqrt{\varepsilon_{12}\varepsilon_{21}}$), and for all sufficiently small (if $\varepsilon_{21}=0$) or large (if $\varepsilon_{12}=0$) $\varrho$ otherwise.

*Proof.* $a,b\in T$, $\delta=b-a$, $c=(a_1,b_2)\in T$ ($T$ is a product). $F^1(b)-F^1(a)=[F^1(b)-F^1(c)]+[F^1(c)-F^1(a)]$; (G) for the pair $(c,b)$ (equal second coordinates), (L) for $(a,c)$ (equal first coordinates):
$$(F^1(b)-F^1(a))\delta_1\ge\mu_1\delta_1^2-\varepsilon_{12}|\delta_1||\delta_2| ;$$
symmetrically, with $c'=(b_1,a_2)$, $(F^2(b)-F^2(a))\delta_2\ge\mu_2\delta_2^2-\varepsilon_{21}|\delta_1||\delta_2|$. With $y_1=\varrho\delta_1$, $y_2=\delta_2$:
$$\langle F(b)-F(a),\delta\rangle_w\ge\mu_1y_1^2+\mu_2y_2^2-2\kappa(\varrho)|y_1||y_2|\ge\mu_w(\varrho)(y_1^2+y_2^2)=\mu_w(\varrho)|\delta|_w^2,$$
the last step being the smallest eigenvalue of $\begin{pmatrix}\mu_1&-\kappa\\-\kappa&\mu_2\end{pmatrix}$ applied to $(|y_1|,|y_2|)$. $\mu_w>0\iff\kappa^2<\mu_1\mu_2$. $\min_\varrho\kappa(\varrho)=\sqrt{\varepsilon_{12}\varepsilon_{21}}$ if both are positive; if $\varepsilon_{21}=0$, $\kappa(\varrho)=\varrho\varepsilon_{12}/2\to0$ as $\varrho\to0$ (symmetrically). $\square$

The proof uses the product structure of $T$ through the corner points $c,c'$. For non-product $T$ the conclusion of Theorem 2.2 can fail: the reviewer exhibits two zeros on two disjoint squares ($\mu_i=1$, $\varepsilon_{ij}=0$) and on a connected corridor with (K) ($\varepsilon_{12}\varepsilon_{21}=0.031<\mu_1\mu_2=0.694$), `review/review_checks.py`.

**Theorem 2.2 (two-unknown reset).** Under (G), (L), (C), (K), (Br) there is exactly one map $d:X\to T$ with $F(x,d(x))=0$. It is continuous on $X$, and for every $a\in T$ and every $\varrho>0$ with $\mu_w(\varrho)>0$ (Lemma 2.1):
$$\varrho^2(d_1(x)-a_1)^2+(d_2(x)-a_2)^2\le\mu_w(\varrho)^{-2}\big(\varrho^2F^1(x,a)^2+F^2(x,a)^2\big),\qquad|d_i(x)|\le r_i .$$

*Proof.* Existence for fixed $x$: Poincaré–Miranda (N14 Lemma 1.2) for $G=F(x,\cdot)$ on $T$. On the face $d_1=r_1$: (G) for $((0,d_2),(r_1,d_2))$ and (L) for $((0,0),(0,d_2))$ give $F^1(x,(r_1,d_2))\ge F^1(x,0)-\varepsilon_{12}|d_2|+\mu_1r_1\ge\mu_1r_1-|F^1(x,0)|-\varepsilon_{12}r_2\ge0$ by (Br); on $d_1=-r_1$ similarly $F^1\le0$; the same for $F^2$ on $d_2=\pm r_2$. Uniqueness, the bound and continuity: Lemma 2.1 gives $\mathrm{Response}_2(X,T,w,\mu_w,F)$; Lemmas 1.3, 1.4. $\square$

**Proposition 2.3 (sharpness of (K)).** $M=\begin{pmatrix}\mu_1&-\varepsilon_{12}\\-\varepsilon_{21}&\mu_2\end{pmatrix}$, $F(x,d)=Md$ satisfies (G), (L) with equality and (C); if $\varepsilon_{12}\varepsilon_{21}=\mu_1\mu_2$ its zero set is the line $\ker M\ne0$, so uniqueness fails. (K) cannot be weakened to $\le$. Under (Br), $\varepsilon_{12}\varepsilon_{21}\le\mu_1\mu_2$ holds automatically ($\varepsilon_{12}r_2\le\mu_1r_1$, $\varepsilon_{21}r_1\le\mu_2r_2$), with equality only if $F(\cdot,0)\equiv0$ and both brackets are equalities.

*Proof.* $\det M=\mu_1\mu_2-\varepsilon_{12}\varepsilon_{21}$. $\square$

**Corollary 2.4 (triangular case).** If $\varepsilon_{12}=0$ (the first residual does not depend on $d_2$), (K) holds for every $\varepsilon_{21}$, and Theorem 2.2 applies with (Br): $|F^1(x,0)|\le\mu_1r_1$, $|F^2(x,0)|+\varepsilon_{21}r_1\le\mu_2r_2$. If both cross constants vanish, Theorem 2.2 is the October `balance_solve` applied to each component, with $X$ in place of $s$.

## 3. The residuals of route W-Oct

Level $k\ge0$, input family $Q:X\to R_{k+1}$ (N14 §3 notation), $X\subseteq\mathbb R^2$ any parameter set, $x\mapsto\beta_{k+1}(Qx)$, $m_k(Qx)$ continuous on $X$ (part of the admission of $Q$). By Proposition P of ROUTE.md §1 (W1, PR #129) the level-$k$ density is $\mathcal Z_k=\rho_kE_k$ with the body $\rho_k=\mathrm{push}_\beta(\rho_{k+1}f_{k+1})$ independent of every trial choice at level $k$ and the soul $E_k$ with $\flat E_k=1$.

Trial at level $k$ with unknowns $d=(d_\beta,d_\mu)$:
- body: an October `Rep` with coupling $\mathrm{base}_\beta(x)+d_\beta$, $\mathrm{base}_\beta(x)=\beta_{k+1}(Qx)+\alpha_k$ (`Advance.lean:51`, `predictor`);
- soul: $\tfrac12\chi^TC\,D_{\mu,z}(V)\chi+\Phi^{\rm trial}(x,d)$ with $\mu=\mathrm{base}_\mu(x)+d_\mu$, $\mathrm{base}_\mu(x)=m_k(Qx)$ the predicted mass map (W4), $z$ fixed by the normalization prescription of W4.

Trial conventions (needed for Lemma 3.1(i)): (T1) the body activities of the trial depend on $(x,d_\beta)$ only; (T2) $\flat\Phi^{\rm trial}=0$; (T3) the body target is $\rho_k=\mathrm{push}_\beta(\rho_{k+1}f_{k+1})$ with $f_{k+1}$ computed from the exact level-$(k+1)$ density, not from the trial soul; (T4) $\mathfrak m$ is linear and $\mathfrak m[\tfrac12\chi^TCD_{\mu,z}\chi]=\mu$. If (T1)–(T3) fail, $\varepsilon_{\beta\mu}\ne0$ in general and Theorem 2.2 is used in its non-triangular form. Recommended normalization: $\mathfrak m[\Phi^{\rm trial}]\equiv0$; then $\lambda_\mu=\varepsilon_{\mu\beta}=0$, $d_\mu=\mathfrak m[-\log E_k]-\mathrm{base}_\mu$ explicitly, and $\mu_k=\mathfrak m[-\log E_k]$, so the condition $\mu_0=0$ is the condition $\mathfrak m[-\log E_0]=0$ (without this normalization the two differ by $\mathfrak m[\Phi^{\rm trial}]$ at level 0).

Residuals:
$$F^\beta(x,d)=\text{October residual of §0 for the body trial},\qquad F^\mu(x,d)=\mathrm{base}_\mu(x)+d_\mu+\mathfrak m\big[\Phi^{\rm trial}(x,d)\big]-\mathfrak m\big[-\log E_k(x)\big],$$
$\mathfrak m$ the gauge-invariant mass-channel functional of the soul quadratic part (the scalar channel of the extraction of `13_wilson_interface.md` §8; W4/Cliff40 13).

**Lemma 3.1 (structure).** Under (T1)–(T4): (i) $F^\beta$ depends on $d$ only through $d_\beta$: $\varepsilon_{\beta\mu}=0$. (ii) If $\mathfrak m[\Phi^{\rm trial}(x,d)]$ is $\lambda_\mu$-Lipschitz in $d_\mu$ with $\lambda_\mu<1$ and $\varepsilon_{\mu\beta}$-Lipschitz in $d_\beta$, then $F^\mu$ satisfies (G) with $\mu_\mu=1-\lambda_\mu$ and (L) with $\varepsilon_{\mu\beta}$. (iii) If the October `response` hypothesis holds for the body trial with margin $\mu_\beta$ (`Reset.lean:131-140`), $F^\beta$ satisfies (G) with $\mu_\beta$.

*Proof.* (i) By (T1)–(T3) neither the body trial nor the body target contains $d_\mu$; hence the October residual of the body trial does not. (ii) $F^\mu(x,b)-F^\mu(x,a)=(b_\mu-a_\mu)+\mathfrak m[\Phi^{\rm trial}(x,b)]-\mathfrak m[\Phi^{\rm trial}(x,a)]$ for $a_\beta=b_\beta$; multiply by $b_\mu-a_\mu$. (iii) `response` gives the October gain, which is (G) for $n=1$. $\square$

By Lemma 3.1 and Corollary 2.4 the coupled reset is triangular: every $\varepsilon_{\mu\beta}<\infty$ is admissible.

**Theorem 3.2 (conditional one-step reset).** Fix $k$, a parameter set $X\subseteq\mathbb R^2$ and $Q$ with $x\mapsto\beta_{k+1}(Qx),\,m_k(Qx)$ continuous on $X$. Assume (T1)–(T4), the hypotheses of Proposition P at level $k+1$ (so the body target is positive), and on $X\times T$, $T=[-r_\beta,r_\beta]\times[-r_\mu,r_\mu]$ with $r_\beta,r_\mu>0$:
- (I1) the hypotheses of Lemma 3.1 (ii), (iii) with constants $\mu_\beta,\lambda_\mu,\varepsilon_{\mu\beta}$;
- (I2) (C) for $F=(F^\beta,F^\mu)$;
- (I3) $|F^\beta(x,0)|\le\mu_\beta r_\beta$, $|F^\mu(x,0)|+\varepsilon_{\mu\beta}r_\beta\le(1-\lambda_\mu)r_\mu$;
- (I4) the trial with the solved $d$ is admitted at level $k$ (`Lives` at level $k$, the activity and continuity clauses of `Curve`, and the soul class of W5).

Then there is a unique continuous $d=(d_\beta,d_\mu):X\to T$ with $F(x,d(x))=0$, and the level-$k$ output $T_kx$ satisfies, for all $x\in X$,
$$\big|\beta_k(T_kx)-\beta_{k+1}(Qx)-\alpha_k\big|\le r_\beta,\qquad\big|\mu_k(T_kx)-m_k(Qx)\big|\le r_\mu ,$$
with $x\mapsto\beta_k(T_kx),\mu_k(T_kx)$ continuous on $X$.

*Proof.* Lemma 3.1, Corollary 2.4, Theorem 2.2; $\beta_k(T_kx)=\mathrm{base}_\beta(x)+d_\beta(x)$, $\mu_k(T_kx)=\mathrm{base}_\mu(x)+d_\mu(x)$; continuity of sums of continuous maps. $\square$

(I1)–(I4) are the quantitative content of the interacting one-step theorem (Cliff40 06, 12, 13, 15); they are not proved here.

## 4. Insertion into Corollary S2

N14 Corollary S2 needs (S-i), (S-ii) (the properties of $\mathrm{Surface}_k$), (H1) $|\beta_{k+1}(v)-\beta_k(u)-s\,l_k|\le\mathrm{drift}_{k+1}$ for $\mathrm{Relays}_k(u,v)$ (orientation of N14: level $k$ coarser, $l_k=\log L_k$), (H2) the mass gate, (H3) the initial map $F$ on $W_N$ with $\beta_N(F(b,m))=b$, $\mu_N(F(b,m))=m$, $\mathrm{Lives}_N$, $\mathrm{Starter}$, and (H4) advances on every nonempty compact $X$; by N14 Remark 3.1 (H1), (H2), (H4) are needed only for inputs in the windows and for $X\subseteq W_N$. Here
$$\mathrm{Relays}_k(u,v):\iff\text{the other October `Relays` fields}\ \wedge\ |\beta_{k+1}(v)-\beta_k(u)-s\,l_k|\le\mathrm{drift}_{k+1}\ \wedge\ \big(|\mu_{k+1}(v)|\le\rho_{k+1}\Rightarrow\exists z\ge z_{-,k}:\ |\mu_k(u)-zL_k\mu_{k+1}(v)|\le\sigma_k\big).$$

**Proposition 4.1.** Assume (S-i), (S-ii), (H3), Theorem 3.2 at every level $0\le k<N$ on every nonempty compact $X\subseteq W_N$ for every admitted input family, with constants $r_{\beta,k},r_{\mu,k}>0$, and:
- (P1) $|\alpha_k+s\,l_k|+r_{\beta,k}\le\mathrm{drift}_{k+1}\le\tfrac s4l_k$;
- (P2) for $v$ admitted at level $k+1$ with $|\mu_{k+1}(v)|\le\rho_{k+1}$: $|m_k(v)-z(v)L_k\mu_{k+1}(v)|\le\tau_k$, $z(v)\ge z_{-,k}>0$;
- (P3) $\rho_{k+1}=2(\rho_k+\sigma_k)/(z_{-,k}L_k)$ with $\sigma_k=\tau_k+r_{\mu,k}$, $\sigma_0>0$, $\rho_0=0$.

Then (H1), (H2) (with $\sigma_k$), (H4) hold for $\mathrm{Relays}_k$ as defined above, and N14 Corollary S2 gives a trail with $\beta_0=\bar\beta$, $\mu_0=0$, $|\beta_k-\bar\beta-s\,t_k|\le\sum_{j<k}\mathrm{drift}_{j+1}$, $|\mu_k|\le\rho_k$.

*Proof.* (H1): $\beta_{k+1}(Qx)-\beta_k(T_kx)-s l_k=-(\alpha_k+s l_k)-d_\beta(x)$, so $|\cdot|\le|\alpha_k+sl_k|+r_{\beta,k}$ by Theorem 3.2 and (P1). This is the October `kinetic` clause $|\alpha+s\log L|+1\le\mathrm{drift}$ (`S/YM/PCalc/Loop.lean:74-116`, digest 03 §7) with $1$ replaced by $r_{\beta,k}$. (H2): $|\mu_k(T_kx)-z L_k\mu_{k+1}(Qx)|\le|d_\mu|+|m_k-zL_k\mu_{k+1}|\le r_{\mu,k}+\tau_k=\sigma_k$; N14 Lemma M with (P3) and N14 Lemma R(i) ($z_{-,k}L_k\rho_{k+1}-\sigma_k-\rho_k=\rho_k+\sigma_k>0$). (H4): Theorem 3.2 on $X$ with (I4) gives $T_k$ with $\mathrm{Surface}_k(T_k,X)$ and $\mathrm{Lives}_k$, $\mathrm{Relays}_k$; the windows of the premise of (H4) are those of (H1), (H2). Corollary S2 with (S-i), (S-ii), (H3): N14 §3.2. Without (H3) the conclusion fails: with $R_N=\lbrace\beta=\mathrm{floor}_N\rbrace$ and the step maps of check E every other hypothesis holds and $\beta_0<\bar\beta$ (review O1). $\square$

**Remark 4.2 (orientation).** The gate of N14 (H2) needs only $z_{-,k}>0$ together with (P3); $z_{-,k}L_k>1$ is neither implied nor used. If $z\le-z_{-,k}<0$ on the whole window at some levels, the coordinates $\mu'_k=\epsilon_k\mu_k$, $\epsilon_N=1$, $\epsilon_k=\epsilon_{k+1}\operatorname{sgn}z_k$, satisfy the gate, the windows being symmetric, and Theorem S applies to $(\beta,\mu')$ (review O4). The gate fails only if $z$ changes sign on a window or $z_{-,k}\to0$ faster than (P3) allows.

**Remark 4.3 (relation to N14 review item 2).** The reset of §1–3 holds on arbitrary parameter sets. In the October source `Income`, `Remainder` (`Advance.lean:78-120`) are stated for arbitrary `s`; the restriction to intervals is in their supplier `Supplier.hands` (`S/YM/UVNext/COUPLING_RESET/Stability.lean:44-47`) and in `Offering.holds`/`glazing` (N14 §4.3(b)). It concerns the analogues of all of (I1)–(I4).

## 5. What remains conditional

| input | content | source of proof |
|---|---|---|
| (I1) $\mu_\beta$ | October `response` margin for the body trial with the fermion factor $f_{k+1}$ | W3 (#117), Cliff40 06 |
| (I1) $\lambda_\mu,\varepsilon_{\mu\beta}$ | Lipschitz constants of the mass channel of the trial soul | W4 (#118), W5 (#119), Cliff40 12 |
| (I3) | the residual at $d=0$ is small: predictor accuracy for $\beta$ and $\mu$ | Cliff40 06, 13 |
| (I4) | admission of the solved trial at level $k$ | Cliff40 15 |
| (P2) | mass map $m_k(v)=zL_k\mu_{k+1}+O(\tau_k)$ with $z>0$ on the interacting critical domain | W4, Cliff40 05, 13 |
| (P1) | slope $s$ and drift for the Wilson–Majorana measure | W3, Cliff40 06 |

## 6. Replay

```sh
python3 -I -B verify_coupled_reset.py
```

Output `coupled_reset_verification.json` (numpy, seed 20261126, 32 s). Constructed residuals only; nothing about the Wilson–Majorana measure is tested.

| check | content | result |
|---|---|---|
| A | Lemma 2.1 on 317 random $(\mu_i,\varepsilon_{ij})$ with $\varepsilon_{12}\varepsilon_{21}<0.98\,\mu_1\mu_2$ (15% with $\varepsilon_{12}=0$), residuals satisfying (G), (L) by construction | 63400 pairs, $\min\langle F(b)-F(a),\delta\rangle_w/(\mu_w|\delta|_w^2)=1.0014$; $\mu_w$ = smallest eigenvalue to $4\times10^{-16}$ |
| B | Theorem 2.2 on a disconnected compact $X$ (two discs, 925 grid points), box from (Br) | residual $\le2\times10^{-16}$; posterior ratio $\le0.36$; modulus ratio of Lemma 1.4 $\le0.35$; multi-start spread $3\times10^{-16}$ |
| C | Proposition 2.3 in exact rationals | $\det M=0$, kernel vector checked, 3 cases |
| D | Theorem 1.6, $n=3$, weighted ball | monotonicity ratio $\ge1.0020$; residual $10^{-16}$; bound ratio $\le0.54$ |
| E | Proposition 4.1, toy flow $N=4$, $L=(3,3,5,3)$, $z=0.9$, $\sigma_k\le0.004$ | gates (H1), (H2) on all faces; target $(\bar\beta,0)$ hit with residual $4\times10^{-16}$ at bare $(\beta,\mu)=(2.4931,-5.36\times10^{-4})$; trail inside all windows, $\rho=(0,0.0030,0.0044,0.0029,0.0036)$ |

## 7. Status

| id | statement | status |
|---|---|---|
| 1.2–1.4 | inverse, posterior, uniqueness, continuity with modulus, arbitrary parameter space | proved |
| 1.5 | acute-angle zero lemma (from (B)) | proved |
| 1.6 | $n$-unknown balance solve: existence, uniqueness, continuity, bound | proved |
| 2.1 | componentwise gains $\Rightarrow$ weighted strong monotonicity, $\mu_w$ explicit | proved |
| 2.2 | two-unknown reset on a box with brackets | proved |
| 2.3 | sharpness of (K) | proved |
| 2.4 | triangular case | proved |
| 3.1 | structure of the W-Oct residuals ($\varepsilon_{\beta\mu}=0$) | proved under the trial conventions (T1)–(T4) and Proposition P (W1) |
| 3.2 | conditional one-step reset | conditional on (T1)–(T4), Proposition P at level $k+1$, (I1)–(I4), $r_\beta,r_\mu>0$ |
| 4.1 | (H1), (H2), (H4) and the two-parameter trail | conditional on (S-i), (S-ii), (H3), Theorem 3.2 at all levels $0\le k<N$ and (P1)–(P3); corrected after review (O1, O2) |

Not proved here: (I1)–(I4), (P1)–(P3) for the Wilson–Majorana measure; Lean formalization (no Lean toolchain on the operator's machine at this time).

## 8. Review record

Independent AI review (Claude Code subagent distinct from the author): [review/REVIEW.md](review/REVIEW.md), own checks `review/review_checks.py`, rerun of the author's script (A–E pass; JSON identical except runtime). No statement of §1, §2 false; Theorem 3.2 confirmed as conditional; Proposition 4.1 false as first written (missing (H3), (S-i), (S-ii)) and corrected. Objections and disposition:

| # | severity | objection | disposition |
|---|---|---|---|
| O1 | gap | Proposition 4.1 omitted (H3), (S-i), (S-ii); counterexample with $R_N=\lbrace\beta=\mathrm{floor}_N\rbrace$ | hypotheses added; counterexample recorded in the proof |
| O2 | gap | $\mathrm{Relays}_k$ undefined | defined in §4 |
| O3 | gap | Lemma 3.1(i) needs explicit trial conventions | (T1)–(T4) added; non-triangular fallback stated |
| O4 | minor | negative fixed-sign $z$ does not break the gate | Remark 4.2 corrected (sign flip) |
| O5 | minor | line numbers and attribution in §0, Remark 4.3 | corrected |
| O6 | minor | ranges $r>0$, $r_\beta,r_\mu>0$, $k=0$, choice of $\varrho$ | corrected |
| O7 | minor | $\mu_0=0$ versus $\mathfrak m[-\log E_0]=0$ | normalization $\mathfrak m[\Phi^{\rm trial}]\equiv0$ recommended in §3 |

Additional reviewer findings recorded: (Br) implies $\varepsilon_{12}\varepsilon_{21}\le\mu_1\mu_2$ (added after Proposition 2.3); Theorem 2.2 can fail for non-product $T$ (added after Lemma 2.1); uniqueness is relative to $T$ (zeros outside $T$ may exist).

