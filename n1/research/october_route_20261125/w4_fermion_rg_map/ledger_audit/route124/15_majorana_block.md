# 15 — A Majorana block map on the October block geometry

Issue #85 (october-recovery). Role: author. Read-only on every source. Replay: `verify_majorana_block.py`, output `majorana_block_verification.json` (same directory).

## 0. Sources and tags

October Lean source, paths relative to `submissions/openai-20261028/submission/`, lines opened for this note:
`YM/Lattice/Site.lean:17-21,35-38,51-59`; `YM/Lattice/Subdivision.lean:22-29,78-81,98-114,117,138-157`; `YM/Lattice/Scale.lean:28-34,55-58,67,76,78-81`; `YM/Lattice/Box.lean:13,20,36-44`; `YM/Lattice/Path.lean:132-133,145-148,160-161,224-225`; `YM/Space/Index.lean:20,23-26,62-63`; `YM/RG/Patch.lean:29-34,51,55,85-88,99-106,148-155`; `YM/RG/Block.lean:22-25,30,32-34,36-51,68-72,77-79`; `YM/RG/Push.lean:13,37-39`; `YM/RG/History.lean:88-91,97-103,120-128`; `YM/Branch/Covariant.lean:50-72`; `YM/Maxwell/Wick.lean:10`.

Project notes (ref `M` = `origin/codex/n1-milestone-map-20261124`, lines of `git show M:<path> | cat -n`): `n1/research/stage30_20261124/wilson/exact_blocking.md:12-22,66-127,157-165` (`eb`); `n1/research/stage30_20261124/wilson/fine/gap_and_locality.md:20-31,64-128` (`gl`). Digest `13_wilson_interface.md` §1.2, §1.5, §8.1, §9. Numerical conventions of $D_W$: `wt-b08/n1/research/team_20261124/b08/verify_mass_convexity.py:22-24,104-120`.

Tags: **PROVED** = proved in this note; **FORMAL** = October Lean statement at the cited lines; **NOTE** = project proof note; **NUM** = number from `majorana_block_verification.json` (finite check, not a proof).

## 1. Definitions

**1.1 Lattice.** $L\ge3$ odd, $h=(L-1)/2$, $I_h=\lbrace -h,\dots,h\rbrace$; $n_\mu\ge1$, $N_\mu=n_\mu L$ ($\mu=0,1,2,3$; $\mu=0$ is time);
$$\Lambda=\prod_\mu\mathbb Z/N_\mu,\qquad\Lambda_c=\prod_\mu\mathbb Z/n_\mu,\qquad V=\lvert\Lambda\rvert,\quad V_c=\lvert\Lambda_c\rvert,\qquad B(X)=\lbrace LX+r:\ r\in I_h^4\rbrace\ (X\in\Lambda_c),\qquad\Lambda=\bigsqcup_{X}B(X).$$
(Each class mod $L$ has exactly one representative in $I_h$ because $L=2h+1$. FORMAL counterpart: `lift_centers`, `Site.lean:56-57`; `assemble`, `assemble_bijective`, `Subdivision.lean:98-112`.)

**1.2 Links.** $U_{x,\mu}\in SU(2)$; $\mathrm{Ad}(u)_{ab}=\tfrac12\operatorname{tr}(\sigma_au\sigma_bu^\dagger)\in SO(3)$. Seam $\tau\in\mathbb Z/N_0$: $s_\mu(x)=-1$ if $\mu=0$ and $x_0=\tau$, $s_\mu(x)=+1$ otherwise.
$$W_{x,\mu}=s_\mu(x)\,\mathrm{Ad}(U_{x,\mu})\in O(3),\qquad W_{x\to x+e_\mu}=W_{x,\mu},\qquad W_{x+e_\mu\to x}=W_{x,\mu}^T,$$
$$W(\wp)=W_{z_0\to z_1}W_{z_1\to z_2}\cdots W_{z_{k-1}\to z_k}\in O(3)\quad\text{for a nearest-neighbour path }\wp=(z_0,\dots,z_k),\qquad W(\text{empty path})=\mathbf 1 .$$
Every statement of §§2–6 is proved for an arbitrary map $W:\Lambda\times\lbrace0,1,2,3\rbrace\to O(3)$ ("link field"); the form $W=s\,\mathrm{Ad}(U)$ is used only where $U$, $s$ or $\tau$ appear explicitly.

**1.3 Spaces and operators.** $\mathcal H=\mathbb C^\Lambda\otimes\mathbb C^3\otimes\mathbb C^4$, $\mathcal H_c=\mathbb C^{\Lambda_c}\otimes\mathbb C^3\otimes\mathbb C^4$ (site, colour, spin), standard inner products.
$$(T_\mu\psi)(x)=W_{x,\mu}\,\psi(x+e_\mu),\qquad T_\mu\ \text{real},\quad T_\mu^\dagger T_\mu=\mathbf 1,\qquad (T_\mu^\dagger\psi)(x)=W_{x\to x-e_\mu}\psi(x-e_\mu),$$
$$\gamma_0=\sigma_3\otimes\mathbf 1_2,\quad\gamma_i=-\sigma_2\otimes\sigma_i=\begin{pmatrix}0&i\sigma_i\\-i\sigma_i&0\end{pmatrix},\quad C=\sigma_1\otimes\varepsilon=\begin{pmatrix}0&\varepsilon\\\varepsilon&0\end{pmatrix},\quad\varepsilon=i\sigma_2,\quad\gamma_5=\gamma_0\gamma_1\gamma_2\gamma_3,$$
$$D_W(m)=m+4-\tfrac12\sum_{\mu}\big[(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger\big],\qquad C_f=\mathbf 1_\Lambda\otimes\mathbf 1_3\otimes C,\qquad C_c=\mathbf 1_{\Lambda_c}\otimes\mathbf 1_3\otimes C .$$
(Same $D_W$ as NOTE `gl:24-31` and `verify_mass_convexity.py:104-120`.)

**Lemma 1.1 (spin algebra).** (a) $\gamma_\mu^\dagger=\gamma_\mu$, $\lbrace\gamma_\mu,\gamma_\nu\rbrace=2\delta_{\mu\nu}$. (b) $C$ real, $C^T=-C$, $C^2=-1$. (c) $C\gamma_\mu C^{-1}=-\gamma_\mu^T$ for every $\mu$ (the sign $+$ holds for no $\mu$). (d) $\gamma_5=-\sigma_1\otimes\mathbf 1_2$, $\gamma_5^2=1$, $\gamma_5\gamma_\mu=-\gamma_\mu\gamma_5$, $\gamma_5^T=\gamma_5$. (e) $B:=C\gamma_5=-\mathbf 1_2\otimes\varepsilon$ satisfies $B\gamma_\mu B^{-1}=\gamma_\mu^T=\overline{\gamma_\mu}$, $B^TCB=C$, $\det B=1$.

*Proof.* (a), (b): Pauli algebra, $\varepsilon^2=-1$, $\varepsilon^T=-\varepsilon=\varepsilon^{-1}$. (c): $C\gamma_0C^{-1}=\sigma_1\sigma_3\sigma_1\otimes\mathbf 1=-\gamma_0=-\gamma_0^T$. $\varepsilon\sigma_i\varepsilon^{-1}=-\sigma_i^T$ ($i=1$: $\varepsilon\sigma_1\varepsilon^{-1}=-\sigma_1$; $i=2$: $\sigma_2=-\sigma_2^T$; $i=3$: $\varepsilon\sigma_3\varepsilon^{-1}=-\sigma_3$), hence $C\gamma_iC^{-1}=-\sigma_1\sigma_2\sigma_1\otimes\varepsilon\sigma_i\varepsilon^{-1}=-\sigma_2\otimes\sigma_i^T=-\gamma_i^T$ since $\gamma_i^T=-\sigma_2^T\otimes\sigma_i^T=\sigma_2\otimes\sigma_i^T$. (d): $\gamma_5=-\sigma_3\sigma_2^3\otimes\sigma_1\sigma_2\sigma_3=-i\sigma_3\sigma_2\otimes\mathbf 1=-\sigma_1\otimes\mathbf 1$. (e): $B=(\sigma_1\otimes\varepsilon)(-\sigma_1\otimes\mathbf 1)=-\mathbf 1\otimes\varepsilon$; $B\gamma_\mu B^{-1}=-C\gamma_\mu C^{-1}=\gamma_\mu^T$ by (c), (d); $\gamma_\mu^T=\overline{\gamma_\mu}$ by (a); $B^TCB=\sigma_1\otimes\varepsilon^T\varepsilon\varepsilon=C$; $\det B=(\det\varepsilon)^2=1$. $\square$

**Lemma 1.2 ($D_W$).** For every link field $W$ and $m\in\mathbb R$:
$$\text{(a)}\ \ \tfrac12\big(D_W+D_W^\dagger\big)=m+\tfrac12\sum_\mu(T_\mu-1)^\dagger(T_\mu-1);\qquad\text{(b)}\ \ (C_fD_W)^T=-C_fD_W;\qquad\text{(c)}\ \ \overline{D_W}=B_fD_WB_f^{-1},\ \ B_f=\mathbf 1\otimes\mathbf 1\otimes B .$$
*Proof.* $T_\mu$ acts on site and colour, $\gamma_\mu$ on spin; they commute. (a) $D_W^\dagger=m+4-\tfrac12\sum[(1-\gamma_\mu)T_\mu^\dagger+(1+\gamma_\mu)T_\mu]$, so $\tfrac12(D_W+D_W^\dagger)=m+4-\tfrac12\sum(T_\mu+T_\mu^\dagger)=m+\tfrac12\sum(2-T_\mu-T_\mu^\dagger)$ and $(T_\mu-1)^\dagger(T_\mu-1)=2-T_\mu-T_\mu^\dagger$. (b) $T_\mu^T=T_\mu^\dagger$ ($T_\mu$ real), so $D_W^T=m+4-\tfrac12\sum[(1-\gamma_\mu^T)T_\mu^\dagger+(1+\gamma_\mu^T)T_\mu]$; by Lemma 1.1(c) $(1\mp\gamma_\mu^T)C=C(1\pm\gamma_\mu)$, hence $D_W^TC_f=C_fD_W$ and $(C_fD_W)^T=D_W^TC_f^T=-C_fD_W$. (c) $T_\mu$, $m$ real and Lemma 1.1(e). $\square$

**1.4 Shortest paths, transports, $Q$.** For $r\in I_h^4$: $\mathcal P(r)$ = set of paths from $0$ with $\lvert r\rvert_1$ steps, exactly $\lvert r_\mu\rvert$ of them equal to $\operatorname{sgn}(r_\mu)e_\mu$ for each $\mu$; $\#\mathcal P(r)=M(r):=\lvert r\rvert_1!/\prod_\mu\lvert r_\mu\rvert!$. For $x=LX+r$: $\mathcal P(X,x)=LX+\mathcal P(r)$ (mod $N$).

$\mathcal P(X,x)$ is the set of shortest paths from $LX$ to $x$ in the nearest-neighbour graph of $\Lambda$: the graph distance is $\sum_\mu\min_k\lvert r_\mu+kN_\mu\rvert=\lvert r\rvert_1$, attained only at $k=0$, because $\lvert r_\mu\rvert\le h<N_\mu/2$; a path of length $\lvert r\rvert_1$ has net displacement $d\equiv r$ with $\sum\lvert d_\mu\rvert\le\lvert r\rvert_1$, hence $d=r$ and no step is reversed. Every site of such a path lies in $B(X)$.
$$\Pi(X\leftarrow x)=\frac1{M(r)}\sum_{\wp\in\mathcal P(X,x)}W(\wp),\qquad(Q\psi)(X)=L^{-2}\sum_{x\in B(X)}\Pi(X\leftarrow x)\,\psi(x),\qquad Q:\mathcal H\to\mathcal H_c .$$
$$(Q^T\chi)(x)=L^{-2}\,\Pi(X\leftarrow x)^T\chi(X)\quad(x\in B(X)),\qquad\lVert\Pi(X\leftarrow x)\rVert\le1 .$$
$$L_{\rm op}=D_W(m)+b\,Q^TQ\quad(b>0),\qquad D'=b-b^2\,Q\,L_{\rm op}^{-1}Q^T\ \ (\text{when }L_{\rm op}\text{ is invertible}).$$

**1.5 Pfaffians and Berezin integrals.** $\mathcal G_N$ = Grassmann algebra over $\mathbb C$ with generators $\theta_1,\dots,\theta_N$, $N$ even; for $A^T=-A$: $\Omega_A=\tfrac12\theta^TA\theta$; $\operatorname{Pf}(A)$ is defined by $\Omega_A^{N/2}/(N/2)!=\operatorname{Pf}(A)\,\theta_1\cdots\theta_N$.

- (P1) $\operatorname{Pf}(M^TAM)=\det(M)\operatorname{Pf}(A)$ for every $N\times N$ matrix $M$. *Proof.* The substitution $\theta_i\mapsto\sum_jM_{ij}\theta_j$ is an algebra endomorphism; it maps $\Omega_A\mapsto\Omega_{M^TAM}$ and $\theta_1\cdots\theta_N\mapsto\det(M)\theta_1\cdots\theta_N$. $\square$
- (P2) $\operatorname{Pf}(A_1\oplus A_2)=\operatorname{Pf}(A_1)\operatorname{Pf}(A_2)$; $\operatorname{Pf}(tA)=t^{N/2}\operatorname{Pf}(A)$. *Proof.* $\Omega_{A_1}$, $\Omega_{A_2}$ commute and $\Omega_{A_i}^{k}=0$ for $k>N_i/2$; binomial formula. $\square$
- (P3) For any $N\times N$ matrix $E$ (generators $\theta_1..\theta_N,\eta_1..\eta_N$): $\operatorname{Pf}\begin{pmatrix}0&E\\-E^T&0\end{pmatrix}=(-1)^{N(N-1)/2}\det E$. *Proof.* $\Omega=\sum_i\theta_i\beta_i$, $\beta_i=\sum_jE_{ij}\eta_j$; $\Omega^N/N!=\theta_1\beta_1\cdots\theta_N\beta_N=(-1)^{N(N-1)/2}\theta_1\cdots\theta_N\beta_1\cdots\beta_N$, $\beta_1\cdots\beta_N=\det(E)\eta_1\cdots\eta_N$. $\square$
- (P4) $\operatorname{Pf}(A)^2=\det A$. *Proof.* With $M=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ ($\det M=1$ for $N$ even): $M^T(A\oplus(-A))M=\begin{pmatrix}0&A\\A&0\end{pmatrix}=\begin{pmatrix}0&A\\-A^T&0\end{pmatrix}$; by (P1)–(P3) $(-1)^{N/2}\operatorname{Pf}(A)^2=(-1)^{N(N-1)/2}\det A$, and $N/2+N(N-1)/2=N^2/2$ is even. $\square$
- (P5) For $\mathfrak M=\begin{pmatrix}A&E\\-E^T&D\end{pmatrix}$ antisymmetric, blocks of even size: $\operatorname{Pf}\mathfrak M=\operatorname{Pf}(A)\operatorname{Pf}(D+E^TA^{-1}E)$ if $A$ is invertible; $\operatorname{Pf}\mathfrak M=\operatorname{Pf}(A+ED^{-1}E^T)\operatorname{Pf}(D)$ if $D$ is invertible. *Proof.* $\mathfrak M=M_1^T\big(A\oplus(D+E^TA^{-1}E)\big)M_1$, $M_1=\begin{pmatrix}1&A^{-1}E\\0&1\end{pmatrix}$; $\mathfrak M=M_2^T\big((A+ED^{-1}E^T)\oplus D\big)M_2$, $M_2=\begin{pmatrix}1&0\\-D^{-1}E^T&1\end{pmatrix}$; (P1), (P2). $\square$
- Berezin integral $\int d\theta\,F$ := coefficient of $\theta_1\cdots\theta_N$ in $F$ (coefficients may lie in a second Grassmann algebra). $\int d\theta\,e^{-\Omega_A}=(-1)^{N/2}\operatorname{Pf}(A)$ (definition of $\operatorname{Pf}$). Normalized integral for an invertible antisymmetric $C$: $\int d_C\theta\,F:=\int d\theta\,F\big/\int d\theta\,e^{-\Omega_C}$, so that
$$\int d_C\theta\ e^{-\frac12\theta^TA\theta}=\frac{\operatorname{Pf}(A)}{\operatorname{Pf}(C)} .$$
- (B1) $\int d\theta\,F(\theta+\eta)=\int d\theta\,F(\theta)$ for odd elements $\eta_i$ of a second Grassmann algebra (a monomial $\prod(\theta_{i_k}+\eta_{i_k})$ has the same coefficient of $\theta_1\cdots\theta_N$ as $\prod\theta_{i_k}$). (B2) For two sets of generators, each of even cardinality, $\int d\chi\int d\lambda=\int d\lambda\int d\chi$.

## 2. (Q1) Algebraic properties and covariance

**(Q1.a) PROVED.** For every link field $W$: the matrix of $Q$ is real; $Q=Q_{\rm col}\otimes\mathbf 1_4$ with $Q_{\rm col}:\mathbb C^\Lambda\otimes\mathbb C^3\to\mathbb C^{\Lambda_c}\otimes\mathbb C^3$;
$$Q\,(\mathbf 1\otimes\Gamma)=(\mathbf 1\otimes\Gamma)\,Q\quad\forall\,\Gamma\in M_4(\mathbb C),\qquad QC_f=C_cQ,\qquad Q^TC_c=C_fQ^T,\qquad Q^\dagger=Q^T .$$
*Proof.* $W(\wp)\in O(3)$ is real and acts on colour only; $Q^TC_c=-(C_cQ)^T=-(QC_f)^T=C_fQ^T$. $\square$

**(Q1.b) Gauge covariance. PROVED.** For $g:\Lambda\to O(3)$ put $W^g_{x,\mu}=g_xW_{x,\mu}g_{x+e_\mu}^T$, $(g\psi)(x)=g_x\psi(x)$, $(g_c\chi)(X)=g_{LX}\chi(X)$. Then
$$T_\mu[W^g]=g\,T_\mu[W]\,g^T,\qquad D_W[W^g]=g\,D_W[W]\,g^T,\qquad Q[W^g]=g_c\,Q[W]\,g^T .$$
For $\mathsf h:\Lambda\to SU(2)$, $U^{\mathsf h}_{x,\mu}=\mathsf h_xU_{x,\mu}\mathsf h_{x+e_\mu}^{-1}$, $g=\mathrm{Ad}\,\mathsf h$: $s\,\mathrm{Ad}(U^{\mathsf h})=(s\,\mathrm{Ad}\,U)^g$, hence $Q(U^{\mathsf h})=g_cQ(U)g^{-1}$ with $g_c$ the restriction of $g$ to the block centres. For $g=z:\Lambda\to\lbrace\pm1\rbrace$ the same formulas relate two positions of the seam.

*Proof.* $W^g_{x\to y}=g_xW_{x\to y}g_y^T$ for neighbours, so $W^g(\wp)=g_{z_0}W(\wp)g_{z_k}^T$ and $\Pi^g(X\leftarrow x)=g_{LX}\Pi(X\leftarrow x)g_x^T$. $\mathrm{Ad}$ is a homomorphism and $s_\mu(x)=\pm1$ is central. $\square$

**(Q1.c) Lattice symmetries, link-field form. PROVED.** Let $R$ be a signed permutation matrix, $Re_\mu=\varrho_\mu e_{\varpi(\mu)}$ ($\varrho_\mu=\pm1$, $\varpi$ a permutation) with $N_{\varpi(\mu)}=N_\mu$ for all $\mu$, and $a\in\Lambda_c$:
$$\phi(x)=Rx+La\ \ (x\in\Lambda),\qquad\phi_c(X)=RX+a\ \ (X\in\Lambda_c),\qquad\phi(LX)=L\phi_c(X),\qquad\phi(B(X))=B(\phi_c(X)).$$
Pull-backs: $(\phi^\ast\psi)(x)=\psi(\phi x)$, $(\phi_c^\ast\chi)(X)=\chi(\phi_cX)$, $(\phi^\ast W)_{x\to y}=W_{\phi x\to\phi y}$ for neighbours $x,y$, i.e. $(\phi^\ast W)_{x,\mu}=W_{\phi x,\varpi(\mu)}$ if $\varrho_\mu=1$ and $(\phi^\ast W)_{x,\mu}=W_{\phi x-e_{\varpi(\mu)},\varpi(\mu)}^T$ if $\varrho_\mu=-1$. Let $S_R\in GL(4,\mathbb C)$ satisfy
$$S_R\,\big(\varrho_\nu\gamma_{\varpi(\nu)}\big)\,S_R^{-1}=\gamma_\nu\quad(\nu=0,\dots,3),\qquad S_R^TCS_R=C .$$
Then, for every link field $W$,
$$Q[\phi^\ast W]\,\phi^\ast=\phi_c^\ast\,Q[W],\qquad T_\nu[\phi^\ast W]\,\phi^\ast=\phi^\ast\,T_{\varpi(\nu)}[W]^{\varrho_\nu},\qquad D_W[\phi^\ast W]\,(S_R\otimes\phi^\ast)=(S_R\otimes\phi^\ast)\,D_W[W],$$
and, since $Q$ commutes with $\mathbf 1\otimes S_R$, also $Q[\phi^\ast W](S_R\otimes\phi^\ast)=(S_R\otimes\phi_c^\ast)Q[W]$.

Existence and uniqueness of $S_R$: $S=i\gamma_\rho\gamma_5$ for the reflection of the axis $\rho$; $S=i(\gamma_\rho-\gamma_\kappa)\gamma_5/\sqrt2$ for the transposition of the axes $\rho\ne\kappa$; products for general $R$. $S_R$ is unique up to sign.

*Proof.* $R(I_h^4)=I_h^4$ gives $\phi(B(X))=B(\phi_c(X))$ (FORMAL counterparts: `Ratio.signed`, `Subdivision.lean:78`; `parent_signed`, `:154`; `box_covariant`, `Box.lean:20`). $\phi$ is a graph automorphism, so $\wp\mapsto\phi\wp$ is a bijection $\mathcal P(X,x)\to\mathcal P(\phi_cX,\phi x)$ and $(\phi^\ast W)(\wp)=W(\phi\wp)$ (FORMAL counterpart: `travel_pull`, `Path.lean:160-161`). Hence $\Pi[\phi^\ast W](X\leftarrow x)=\Pi[W](\phi_cX\leftarrow\phi x)$ and
$$(Q[\phi^\ast W]\phi^\ast\psi)(X)=L^{-2}\sum_{x\in B(X)}\Pi[W](\phi_cX\leftarrow\phi x)\psi(\phi x)=L^{-2}\sum_{y\in B(\phi_cX)}\Pi[W](\phi_cX\leftarrow y)\psi(y)=(Q[W]\psi)(\phi_cX).$$
$(T_\nu[\phi^\ast W]\phi^\ast\psi)(x)=W_{\phi x\to\phi x+\varrho_\nu e_{\varpi(\nu)}}\psi(\phi x+\varrho_\nu e_{\varpi(\nu)})=(\phi^\ast T_{\varpi(\nu)}[W]^{\varrho_\nu}\psi)(x)$. With $(1\mp\gamma_\nu)S_R=S_R(1\mp\varrho_\nu\gamma_{\varpi(\nu)})$:
$$D_W[\phi^\ast W](S_R\otimes\phi^\ast)=(S_R\otimes\phi^\ast)\Big\lbrace m+4-\tfrac12\sum_\nu\big[(1-\varrho_\nu\gamma_{\varpi(\nu)})T_{\varpi(\nu)}^{\varrho_\nu}+(1+\varrho_\nu\gamma_{\varpi(\nu)})T_{\varpi(\nu)}^{-\varrho_\nu}\big]\Big\rbrace=(S_R\otimes\phi^\ast)D_W[W]$$
(for $\varrho_\nu=-1$ the two terms are exchanged). Spin matrices: write $\gamma(v)=\sum_\mu v_\mu\gamma_\mu$; the condition on $S_R$ is $S_R^{-1}\gamma(v)S_R=\gamma(Rv)$, which is stable under products ($S_{R_1}S_{R_2}$ serves $R_2R_1$). $(\gamma_\rho\gamma_5)\gamma_\nu(\gamma_\rho\gamma_5)^{-1}=\gamma_\nu$ for $\nu\ne\rho$ and $=-\gamma_\rho$ for $\nu=\rho$. $S_0=(\gamma_\rho-\gamma_\kappa)/\sqrt2$ has $S_0^2=1$, $S_0\gamma_\rho S_0=-\gamma_\kappa$, $S_0\gamma_\kappa S_0=-\gamma_\rho$, $S_0\gamma_\nu S_0=-\gamma_\nu$ ($\nu\ne\rho,\kappa$), and $\gamma_5$ reverses all four signs. By Lemma 1.1(c),(d): $\gamma_5^T=C\gamma_5C^{-1}$, $(\gamma_\rho\gamma_5)^TC(\gamma_\rho\gamma_5)=-C\gamma_5\gamma_\rho\gamma_\rho\gamma_5=-C$ and likewise $(S_0\gamma_5)^TC(S_0\gamma_5)=-C$; the factor $i$ gives $S^TCS=C$. Uniqueness: if $S,S'$ both intertwine, $S^{-1}S'$ commutes with all $\gamma_\mu$, which generate $M_4(\mathbb C)$, so $S'=cS$; $S'^TCS'=C$ forces $c^2=1$. $\square$

**(Q1.d) Fixed spin structure; effect of the seam. PROVED.** Let $W=s\,\mathrm{Ad}(U)$ with seam $\tau$, and let $\phi$ be as in (Q1.c) with $\varpi(0)=0$. Put $(\phi^\ast U)_{x,\mu}=U_{\phi x,\varpi(\mu)}$ ($\varrho_\mu=1$), $=U_{\phi x-e_{\varpi(\mu)},\varpi(\mu)}^{-1}$ ($\varrho_\mu=-1$), and
$$\tau'=\varrho_0(\tau-La_0)-\tfrac{1-\varrho_0}2\ \ (\mathrm{mod}\ N_0),\qquad z_\phi(x)=\begin{cases}-1,&x_0\in\lbrace\tau'+1,\tau'+2,\dots,\tau\rbrace\ (\mathrm{mod}\ N_0)\\+1,&\text{otherwise}\end{cases}\quad(\text{the set is empty if }\tau'=\tau),$$
$$\hat\phi=z_\phi\,(S_R\otimes\phi^\ast),\qquad\hat\phi_c=z_\phi\vert_{L\Lambda_c}\,(S_R\otimes\phi_c^\ast).$$
Then, with $Q(U)=Q[s\,\mathrm{Ad}\,U]$ etc. (same seam $\tau$ on both sides),
$$Q(\phi^\ast U)\,\hat\phi=\hat\phi_c\,Q(U),\qquad D_W(\phi^\ast U)\,\hat\phi=\hat\phi\,D_W(U),\qquad\hat\phi^TC_f\hat\phi=C_f,\qquad\hat\phi_c^TC_c\hat\phi_c=C_c,$$
$$L_{\rm op}(\phi^\ast U)\,\hat\phi=\hat\phi\,L_{\rm op}(U),\qquad D'(\phi^\ast U)\,\hat\phi_c=\hat\phi_c\,D'(U)\ \ (L_{\rm op}\text{ invertible}).$$
Consequences of the seam:
1. $z_\phi\equiv1$ iff $\tau'=\tau$: for $\varrho_0=+1$ iff $a_0\equiv0$ (mod $n_0$); for $\varrho_0=-1$ iff $2\tau+1\equiv La_0$ (mod $N_0$). For the time reflection fixing the origin ($a=0$) this requires $N_0$ odd and $\tau=(N_0-1)/2$ (a block boundary); for $N_0$ even no seam position is invariant. For $\varrho_0=-1$, $a_0=1$ the position $\tau=h$ satisfies the condition.
2. If $\varpi(0)\ne0$, (Q1.c) holds and $\phi^\ast(s\,\mathrm{Ad}\,U)=(\phi^\ast s)\mathrm{Ad}(\phi^\ast U)$ has its seam on the links of direction $\varpi^{-1}(0)$: the hyperoctahedral elements that move the time axis map the thermal spin structure to a different one.
3. Translations in time by $La_0$ and the time reflection act on fermions through $z_\phi$ (antiperiodic translation).

*Proof.* $(\phi^\ast s)_\mu(x)=s_{\phi x\to\phi x+\varrho_\mu e_{\varpi(\mu)}}$ equals $-1$ iff $\mu=0$ and [$\varrho_0=1$, $(\phi x)_0=\tau$] or [$\varrho_0=-1$, $(\phi x)_0-1=\tau$], i.e. iff $\mu=0$, $x_0=\tau'$. For $\tau'\ne\tau$: $z_\phi(x)s_0(x)z_\phi(x+e_0)$ equals $(+1)(+1)(-1)$ at $x_0=\tau'$, $(-1)(-1)(+1)$ at $x_0=\tau$, and $+1$ elsewhere; so $\phi^\ast s=z_\phi\,s\,z_\phi(\cdot+e_\mu)$ and $\phi^\ast(s\,\mathrm{Ad}\,U)=(s\,\mathrm{Ad}(\phi^\ast U))^{z_\phi}$. By (Q1.b) with $g=z_\phi$ and (Q1.c): $z_{\phi,c}\,Q(\phi^\ast U)\,z_\phi\,\phi^\ast=\phi_c^\ast Q(U)$; multiply by $z_{\phi,c}$ and by $\mathbf 1\otimes S_R$. The same for $D_W$. $\hat\phi=(z_\phi P_\phi)\otimes\mathbf 1_3\otimes S_R$ with $z_\phi P_\phi$ a signed permutation matrix (real orthogonal) and $S_R^TCS_R=C$. On site and colour $Q(\phi^\ast U)=(z_{\phi,c}P_{\phi_c})Q(U)(z_\phi P_\phi)^T$, hence $Q(\phi^\ast U)^TQ(\phi^\ast U)\hat\phi=\hat\phi Q(U)^TQ(U)$; the statements for $L_{\rm op}$ and $D'$ follow. Item 1: solve $\tau'=\tau$; $(N_0-1)/2=jL+h$ for $n_0=2j+1$. $\square$

**(Q1.e) $QQ^T$. PROVED.** For every link field $W$:
$$QQ^T=\bigoplus_{X\in\Lambda_c}L^{-4}\sum_{x\in B(X)}\Pi(X\leftarrow x)\Pi(X\leftarrow x)^T\ \otimes\mathbf 1_4,\qquad0\le QQ^T\le\mathbf 1 .$$
If $W(\wp)=W(\wp')$ for all $\wp,\wp'\in\mathcal P(X,x)$ and all $X,x$, then $QQ^T=\mathbf 1$. This holds if every plaquette of every box $LX+I_h^4$ has $W$-holonomy $\mathbf 1$; in particular at $U=\mathbf 1$ for every seam position $\tau$ (a block crossed by the seam included).

*Proof.* Formula for $Q^T$ in §1.4 and $\lVert\Pi\rVert\le1$. Two elements of $\mathcal P(r)$ differ by adjacent transpositions of steps in different directions; each transposition replaces $W_{z\to z+e}W_{z+e\to z+e+e'}$ by $W_{z\to z+e'}W_{z+e'\to z+e+e'}$ with all four sites in the box; equality is the triviality of that plaquette. Then $\Pi\in O(3)$. At $U=\mathbf 1$: $W=s$, and $s_0(x)s_\nu(x+e_0)s_0(x+e_\nu)s_\nu(x)=s_0(x)s_0(x+e_\nu)=1$ for $\nu\ne0$. $\square$

**Correction to the proposed statement.** $QQ^\dagger=1$ holds at $U=\mathbf 1$ without the restriction "no seam inside the block". For general $U$ only $0\le QQ^T\le1$ holds (NUM: smallest eigenvalue of $QQ^T$ between $0.27$ and $0.29$ on Haar links, $L=3$); the path-averaged $Q$ is not a co-isometry, in contrast to the forest average of NOTE `eb:12-22`, where $QQ^\dagger=1$ on every field. Consequently $QC_f^{-1}Q^T=C_c^{-1}QQ^T\ne C_c^{-1}$ in general.

## 3. (Q2) Norm

**PROVED.** For every link field $W$: $\lVert Q\rVert\le1$.

*Proof.* $\lVert(Q\psi)(X)\rVert\le L^{-2}\sum_{x\in B(X)}\lVert\psi(x)\rVert\le L^{-2}(L^4)^{1/2}\big(\sum_{x\in B(X)}\lVert\psi(x)\rVert^2\big)^{1/2}$; sum over $X$, $\Lambda=\bigsqcup_XB(X)$. $\square$

## 4. (Q3) Poincaré inequality

**Theorem (Q3). PROVED.** For every link field $W$ and every $\psi\in\mathcal H$:
$$\lVert\psi\rVert^2\le A_L\lVert Q\psi\rVert^2+B_L\sum_\mu\lVert(T_\mu-1)\psi\rVert^2,\qquad A_L=1,\qquad B_L=\frac{L^3(L^2-1)}8\qquad(B_3=27,\ B_5=375,\ B_7=2058).$$

*Proof.* For a link $\ell=\lbrace z,z+e_\mu\rbrace$: $d_\ell=\lVert W_{z,\mu}\psi(z+e_\mu)-\psi(z)\rVert=\lVert((T_\mu-1)\psi)(z)\rVert=\lVert W_{z+e_\mu\to z}\psi(z)-\psi(z+e_\mu)\rVert$; $\sum_\ell d_\ell^2=\sum_\mu\lVert(T_\mu-1)\psi\rVert^2$.

Step 1. Fix $X$, $c=LX$. For $x=c+r\in B(X)$, $\wp\in\mathcal P(X,x)$: $v_{x,\wp}=W(\wp)\psi(x)$, weight $1/M(r)$. Total weight $L^4$; weighted mean $L^{-4}\sum_x\Pi(X\leftarrow x)\psi(x)=L^{-2}(Q\psi)(X)=:\bar v$; $\lVert v_{x,\wp}\rVert=\lVert\psi(x)\rVert$. For every $a$: $\sum w\lVert v-a\rVert^2=\sum w\lVert v-\bar v\rVert^2+(\sum w)\lVert\bar v-a\rVert^2$. With $a=0$ and $a=\psi(c)$:
$$\sum_{x\in B(X)}\lVert\psi(x)\rVert^2=\sum_x\frac1{M(r)}\sum_\wp\lVert v_{x,\wp}-\bar v\rVert^2+\lVert(Q\psi)(X)\rVert^2\le\sum_x\frac1{M(r)}\sum_\wp\lVert v_{x,\wp}-\psi(c)\rVert^2+\lVert(Q\psi)(X)\rVert^2 .$$
Step 2. For $\wp=(z_0=c,\dots,z_k=x)$, $k=\lvert r\rvert_1$: $v_{x,\wp}-\psi(c)=\sum_{i=0}^{k-1}W(z_0,\dots,z_i)\big[W_{z_i\to z_{i+1}}\psi(z_{i+1})-\psi(z_i)\big]$, so $\lVert v_{x,\wp}-\psi(c)\rVert^2\le\lvert r\rvert_1\sum_{\ell\in\wp}d_\ell^2$.

Step 3. $\sum_x\frac1{M(r)}\sum_\wp\lvert r\rvert_1\sum_{\ell\in\wp}d_\ell^2=\sum_\ell\kappa_X(\ell)\,d_\ell^2$ with
$$\kappa_X(\ell)=\sum_{x=c+r\in B(X)}\lvert r\rvert_1\,P_x(\ell),\qquad P_x(\ell)=\frac{\#\lbrace\wp\in\mathcal P(X,x):\ell\in\wp\rbrace}{M(r)} .$$
A path in $\mathcal P(X,x)$ is monotone in each coordinate; it uses a given link $\ell=\lbrace z,z+e_\mu\rbrace$ at most once, as its step number $j_\ell$ determined by $\ell$, and only if $\operatorname{sgn}(r_\mu)$ equals the orientation $o_\ell\in\lbrace\pm1\rbrace$ of $\ell$ away from $c$. The uniform distribution on $\mathcal P(r)$ is the uniform distribution on the arrangements of the multiset $\lbrace\operatorname{sgn}(r_\nu)e_\nu\ (\lvert r_\nu\rvert\text{ times})\rbrace$, so the step number $j$ has direction $\mu$ with probability $\lvert r_\mu\rvert/\lvert r\rvert_1$ for each $j$. Hence $\lvert r\rvert_1P_x(\ell)\le\lvert r_\mu\rvert$ and
$$\kappa_X(\ell)\le\sum_{r\in I_h^4,\ \operatorname{sgn}(r_\mu)=o_\ell}\lvert r_\mu\rvert=L^3\sum_{j=1}^hj=\frac{L^3h(h+1)}2=B_L .$$
Step 4. $\kappa_X(\ell)\ne0$ only for links $\ell=\lbrace LX+r,LX+r+e_\mu\rbrace$ with $r,r+e_\mu\in I_h^4$; each such link belongs to one block. Summing Steps 1–3 over $X$ gives the claim. $\square$

Remarks. (i) $A_L=1$ cannot be lowered: $U=\mathbf 1$, no seam, $\psi$ constant gives equality (NUM: smallest eigenvalue of $Q^TQ+B_L\sum_\mu(T_\mu-1)^T(T_\mu-1)-1$ equals $1.0\times10^{-13}$ on case P1 of §9). (ii) $\max_\ell\kappa_X(\ell)=B_L$ exactly, attained at the links at the centre: there $P_x(\ell)=\lvert r_\mu\rvert/\lvert r\rvert_1$ (NUM, exact rational enumeration: $27$, $375$, $2058$ for $L=3,5,7$). (iii) $B_L$ is not claimed optimal. NUM: the smallest $B$ with $Q^TQ+B\sum_\mu(T_\mu-1)^T(T_\mu-1)\ge1$ is $1.0000$ ($L=3$, $U=\mathbf 1$, seam) and $2.6180$ ($L=5$, $U=\mathbf 1$, seam), numerically equal to $1/(4\sin^2\frac\pi{2L})$; between $0.35$ and $0.98$ on the sampled non-trivial fields with $L=3$. No proof of a constant of order $L^2$ on every link field is given here.

## 5. (Q4) Gap of $L_{\rm op}$

**Theorem (Q4). PROVED.** For every link field $W$ (every compact $U$, every seam position), $m\in\mathbb R$, $b>0$, $\psi\in\mathcal H$:
$$\operatorname{Re}\langle\psi,L_{\rm op}\psi\rangle\ge(m+\gamma_{L,b})\lVert\psi\rVert^2,\qquad\gamma_{L,b}=\min\Big(\frac b{A_L},\frac1{2B_L}\Big)=\min\Big(b,\frac4{L^3(L^2-1)}\Big)\qquad\big(\gamma_{3,b}=\min(b,\tfrac1{54}),\ \gamma_{5,b}=\min(b,\tfrac1{750})\big).$$
If $m>-\gamma_{L,b}$: $L_{\rm op}$ is invertible and $\lVert L_{\rm op}^{-1}\rVert\le(m+\gamma_{L,b})^{-1}$, $\lVert(L_{\rm op}^\dagger)^{-1}\rVert\le(m+\gamma_{L,b})^{-1}$.

*Proof.* Lemma 1.2(a) and $Q^\dagger=Q^T$: $\operatorname{Re}\langle\psi,L_{\rm op}\psi\rangle=m\lVert\psi\rVert^2+\tfrac12\sum_\mu\lVert(T_\mu-1)\psi\rVert^2+b\lVert Q\psi\rVert^2\ge m\lVert\psi\rVert^2+\gamma_{L,b}\big[\lVert Q\psi\rVert^2+B_L\sum_\mu\lVert(T_\mu-1)\psi\rVert^2\big]\ge(m+\gamma_{L,b})\lVert\psi\rVert^2$ by (Q3). Then $\lVert L_{\rm op}\psi\rVert\lVert\psi\rVert\ge\operatorname{Re}\langle\psi,L_{\rm op}\psi\rangle$; finite dimension. Same for $L_{\rm op}^\dagger$. $\square$

Remark. For $b\le1/(2B_L)$ the bound is attained: $U=\mathbf 1$, no seam, $\psi$ constant gives $L_{\rm op}\psi=(m+b)\psi$ (§7); NUM: $\lVert L_{\rm op}^{-1}\rVert=200.0000$ at $(m,b)=(-0.005,0.01)$, bound $200$. $\gamma_{L,b}$ decreases with $L$.

## 6. (Q5) Exact Majorana block identity

Generators: $\lambda_i$ ($i\le n_f=12V$), $\chi_j$ ($j\le n_c=12V_c$); normalized integrals $d_C\lambda$ (with $C_f$), $d_C\chi$ (with $C_c$) as in §1.5.
$$K(\chi,\lambda;U)=c_b\exp\Big[-\frac b2(\chi-Q\lambda)^TC_c(\chi-Q\lambda)\Big],\qquad c_b=b^{-6V_c} .$$

**Theorem (Q5). PROVED.** Let $W$ be any link field, $m\in\mathbb R$, $b>0$.

(a) $\int d_C\chi\,K(\chi,\lambda;U)=1$ (identity in the Grassmann algebra of $\lambda$).

(b) $C_fL_{\rm op}$ is antisymmetric. If $L_{\rm op}$ is invertible (in particular if $m>-\gamma_{L,b}$):
$$\int d_C\lambda\ K(\chi,\lambda;U)\,e^{-\frac12\lambda^TC_fD_W(m)\lambda}=b^{-6V_c}\,\frac{\operatorname{Pf}(C_fL_{\rm op})}{\operatorname{Pf}(C_f)}\,\exp\Big[-\frac12\chi^TC_cD'\chi\Big],\qquad D'=b-b^2QL_{\rm op}^{-1}Q^T .$$
(c) $(C_cD')^T=-C_cD'$.

(d) $b^{6V_c}\operatorname{Pf}(C_c)\operatorname{Pf}(C_fD_W(m))=\operatorname{Pf}(C_fL_{\rm op})\operatorname{Pf}(C_cD')$, i.e.
$$\frac{\operatorname{Pf}(C_fD_W(m))}{\operatorname{Pf}(C_f)}=b^{-6V_c}\,\frac{\operatorname{Pf}(C_fL_{\rm op})}{\operatorname{Pf}(C_f)}\,\frac{\operatorname{Pf}(C_cD')}{\operatorname{Pf}(C_c)},\qquad b^{12V_c}\det D_W(m)=\det L_{\rm op}\,\det D' .$$
(e) The three ratios in (d) are real. If $m>-\gamma_{L,b}$: $\operatorname{Pf}(C_fL_{\rm op})/\operatorname{Pf}(C_f)>0$, and $\operatorname{Pf}(C_fD_W(m))/\operatorname{Pf}(C_f)$ and $\operatorname{Pf}(C_cD')/\operatorname{Pf}(C_c)$ have the same sign (or vanish together).

(f) If $L_{\rm op}$ is invertible: $D_W(m)$ is invertible iff $D'$ is, and then $D'^{-1}=b^{-1}+Q\,D_W(m)^{-1}Q^T$.

(g) For every $m$ with $D_W(m)$ invertible: $\operatorname{sgn}\big[\operatorname{Pf}(C_fD_W(m))/\operatorname{Pf}(C_f)\big]=(-1)^{\nu(m)}$, $\nu(m)=\tfrac12\,\#\lbrace j:\ \lambda_j\in\mathbb R,\ \lambda_j<-m\rbrace$, where $\lambda_1,\dots,\lambda_{12V}$ are the eigenvalues of $D_W(0)$ with algebraic multiplicity.

*Proof.* (a) (B1) with the shift $\chi\to\chi+Q\lambda$, then $\int d_C\chi\,e^{-\frac12\chi^T(bC_c)\chi}=\operatorname{Pf}(bC_c)/\operatorname{Pf}(C_c)=b^{6V_c}$ by (P2).

(b) By (Q1.a), $Q^TC_cQ=C_fQ^TQ$ is antisymmetric; with Lemma 1.2(b), $C_fL_{\rm op}$ is antisymmetric. For odd vectors $u,v$ and a matrix $A$: $u^TAv=-v^TA^Tu$. Hence $\lambda^TQ^TC_c\chi=\chi^TC_cQ\lambda$ and
$$-\frac b2(\chi-Q\lambda)^TC_c(\chi-Q\lambda)-\frac12\lambda^TC_fD_W\lambda=-\frac12\lambda^TA\lambda+\lambda^TJ-\frac b2\chi^TC_c\chi,\qquad A=C_fL_{\rm op},\quad J=b\,Q^TC_c\chi .$$
With $\lambda=\lambda'+A^{-1}J$ (B1) and $A^T=-A$: $-\tfrac12\lambda^TA\lambda+\lambda^TJ=-\tfrac12\lambda'^TA\lambda'-\tfrac12J^TA^{-1}J$. $C_f^{-1}Q^TC_c=Q^T$ gives $J^TA^{-1}J=b^2\chi^TC_c^TQL_{\rm op}^{-1}Q^T\chi=-b^2\chi^TC_cQL_{\rm op}^{-1}Q^T\chi$. So the exponent is $-\tfrac12\lambda'^TA\lambda'-\tfrac12\chi^TC_c(b-b^2QL_{\rm op}^{-1}Q^T)\chi$ and $\int d_C\lambda'\,e^{-\frac12\lambda'^TA\lambda'}=\operatorname{Pf}(A)/\operatorname{Pf}(C_f)$.

(c) $L_{\rm op}^TC_f=C_fL_{\rm op}$ gives $C_fL_{\rm op}^{-1}=L_{\rm op}^{-T}C_f$; $(C_cQL_{\rm op}^{-1}Q^T)^T=QL_{\rm op}^{-T}Q^TC_c^T=-QL_{\rm op}^{-T}C_fQ^T=-QC_fL_{\rm op}^{-1}Q^T=-C_cQL_{\rm op}^{-1}Q^T$.

(d) $\mathfrak M=\begin{pmatrix}C_fL_{\rm op}&-bQ^TC_c\\-bC_cQ&bC_c\end{pmatrix}$ is antisymmetric with $E=-bQ^TC_c$, $-E^T=-bC_cQ$. (P5): $D+E^TA^{-1}E=bC_c-b^2C_cQL_{\rm op}^{-1}Q^T=C_cD'$ and $A+ED^{-1}E^T=C_fL_{\rm op}-bQ^TC_cQ=C_fD_W$, so $\operatorname{Pf}(C_fL_{\rm op})\operatorname{Pf}(C_cD')=\operatorname{Pf}\mathfrak M=\operatorname{Pf}(C_fD_W)\operatorname{Pf}(bC_c)$. (Equivalently: integrate (b) over $d_C\chi$, use (a) and (B2).) Determinants: square and use (P4), $\det C_f=\det C_c=1$.

(e) Let $Y$ be $D_W$, $L_{\rm op}$ (fine) or $D'$ (coarse). $\overline Y=B_\bullet YB_\bullet^{-1}$ with $B_\bullet=\mathbf 1\otimes\mathbf 1\otimes B$: Lemma 1.2(c); $Q$ real and spin-trivial. By Lemma 1.1(e), $C_\bullet B_\bullet=B_\bullet^{-T}C_\bullet$, so $C_\bullet\overline Y=(B_\bullet^{-1})^T(C_\bullet Y)B_\bullet^{-1}$ and by (P1) $\overline{\operatorname{Pf}(C_\bullet Y)}=\operatorname{Pf}(C_\bullet\overline Y)=\det(B_\bullet)^{-1}\operatorname{Pf}(C_\bullet Y)=\operatorname{Pf}(C_\bullet Y)$; $\operatorname{Pf}(C_\bullet)$ is real. Positivity: $L_t=(1-t)+tL_{\rm op}$, $t\in[0,1]$; $C_fL_t$ antisymmetric, $\overline{L_t}=B_fL_tB_f^{-1}$, $\operatorname{Re}L_t\ge(1-t)+t(m+\gamma_{L,b})>0$ by (Q4), so $\det L_t\ne0$. $f(t)=\operatorname{Pf}(C_fL_t)/\operatorname{Pf}(C_f)$ is a real polynomial in $t$ with $f(t)^2=\det L_t\ne0$ (P4) and $f(0)=1$; by the intermediate value theorem $f(1)>0$. The last assertion follows from (d).

(f) Determinant identity in (d). $(b-b^2QL_{\rm op}^{-1}Q^T)(b^{-1}+QD_W^{-1}Q^T)=1+bQD_W^{-1}Q^T-bQL_{\rm op}^{-1}Q^T-bQL_{\rm op}^{-1}(L_{\rm op}-D_W)D_W^{-1}Q^T=1$, using $bQ^TQ=L_{\rm op}-D_W$.

(g) $p(m)=\operatorname{Pf}(C_f(D_W(0)+m))/\operatorname{Pf}(C_f)$ is a real polynomial in $m$ (by (e)) with leading coefficient $1$ and $p(m)^2=\det(D_W(0)+m)=\prod_j(m+\lambda_j)$ (P4). Every root of $p$ is a root of $p^2$ with half the multiplicity; non-real roots of $p$ come in conjugate pairs. Hence $\operatorname{sgn}p(m)=(-1)^{\#\lbrace\text{real roots of }p\text{ larger than }m\rbrace}$. $\square$

Remarks. (i) The identities (b)–(d), (f) need only invertibility of $L_{\rm op}$; no inverse of $D_W$ or $D'$ enters (b)–(d). (ii) With $b=1$, $L=3$, $\chi=3^{1/2}\chi'$: $K\,d_C\chi=3^{-6V_c}\exp[-\tfrac32(\chi'-Q\lambda/\sqrt3)^TC_c(\chi'-Q\lambda/\sqrt3)]\,d_C\chi'$, the kernel (3) of NOTE `eb:66-76`; $L_{\rm op}=D_W+Q^TQ$ and $3D'=3-3QL_{\rm op}^{-1}Q^T$ are the operators (5) of `eb:91-96`, with the forest average replaced by the path average of §1.4. (iii) NUM (§9): outside the window $m>-\gamma_{L,b}$ the factor $\operatorname{Pf}(C_fL_{\rm op})/\operatorname{Pf}(C_f)$ changes sign on Haar backgrounds ($m\approx-3.13$, $-3.78$).

## 7. (Q6) Tree-level mass map

**Proposition (Q6). PROVED.** Let $U=\mathbf 1$ and $s\equiv1$ (periodic in all directions). $\iota_f:\mathbb C^3\otimes\mathbb C^4\to\mathcal H$, $(\iota_fv)(x)=v$; $\iota_c$ likewise on $\Lambda_c$. Then
$$D_W(m)\iota_f=m\,\iota_f,\qquad Q\iota_f=L^2\iota_c,\qquad Q^T\iota_c=L^{-2}\iota_f,\qquad L_{\rm op}\iota_f=(m+b)\iota_f,$$
and, if $L_{\rm op}$ is invertible (in particular for $m>-\gamma_{L,b}$; this forces $m+b\ne0$),
$$D'\iota_c=\frac{bm}{b+m}\,\iota_c .$$
With $\chi=L^{1/2}\chi'$: $\tfrac12\chi^TC_cD'\chi=\tfrac12\chi'^TC_c(LD')\chi'$, and on constants
$$m\ \longmapsto\ \mathsf M_{L,b}(m)=\frac{L\,b\,m}{b+m},\qquad\mathsf M_{L,b}'(m)=\frac{Lb^2}{(b+m)^2},\qquad\mathsf M_{L,b}'(0)=L .$$
*Proof.* $T_\mu\iota_f=\iota_f$; $D_W\iota_f=[m+4-\tfrac12\sum_\mu(1-\gamma_\mu+1+\gamma_\mu)]\iota_f$; $\Pi=\mathbf 1$ and $\lvert B(X)\rvert=L^4$; $D'\iota_c=b\iota_c-b^2Q(m+b)^{-1}L^{-2}\iota_f=[b-b^2/(b+m)]\iota_c$. $\square$

For $b=1$, $L=3$: $\mathsf M_{3,1}(m)=3m/(1+m)$, equal to $D_{\mathsf b}(0;m)=2\mathsf bm/(2+(\mathsf b-1)m)$ at block factor $\mathsf b=3$ quoted in `13_wilson_interface.md` §8.1 from `F69:cc/README.md:62-103` (not reopened here).

**Proposition (Q6′): antiperiodic time. PROVED.** Let $U=\mathbf 1$, seam $\tau=N_0-1$ (any other $\tau$ is related by (Q1.b) with $g=z$), $x_0\in\lbrace0,..,N_0-1\rbrace$, $X_0\in\lbrace0,..,n_0-1\rbrace$. Fine momenta $p_0\in\frac{2\pi}{N_0}(\mathbb Z+\tfrac12)$, $p_i\in\frac{2\pi}{N_i}\mathbb Z$; coarse momenta $P_0\in\frac{2\pi}{n_0}(\mathbb Z+\tfrac12)$, $P_i\in\frac{2\pi}{n_i}\mathbb Z$ (all mod $2\pi$). $\psi_{p,v}(x)=e^{ip\cdot x}v$, $\chi_{P,w}(X)=e^{iP\cdot X}w$,
$$d_L(\theta)=\frac1L\sum_{r=-h}^he^{i\theta r}=\frac{\sin(L\theta/2)}{L\sin(\theta/2)},\qquad u_L(p)=\prod_\mu d_L(p_\mu),\qquad\hat D(p)=m+\sum_\mu(1-\cos p_\mu)+i\sum_\mu\gamma_\mu\sin p_\mu .$$
Then $T_\mu\psi_{p,v}=e^{ip_\mu}\psi_{p,v}$, $D_W\psi_{p,v}=\psi_{p,\hat D(p)v}$, $Q\psi_{p,v}=L^2u_L(p)\chi_{Lp,v}$, $Q^T\chi_{P,w}=L^{-2}\sum_{l\in(\mathbb Z/L)^4}u_L(p_l)\psi_{p_l,w}$ with $p_l=(P+2\pi l)/L$, $\sum_lu_L(p_l)^2=1$; and if $L_{\rm op}$ is invertible and $\hat D(p_l)$ is invertible for all $l$ (both true for $m>-\gamma_{L,b}$; the second for every $m\notin\lbrace-2,-4,-6,-8\rbrace$):
$$D'\chi_{P,w}=\chi_{P,D'(P)w},\qquad D'(P)=\Big[b^{-1}+\sum_{l\in(\mathbb Z/L)^4}u_L(p_l)^2\,\hat D(p_l)^{-1}\Big]^{-1}\otimes\mathbf 1_3 .$$
There is no mode $P=0$ ($P_0\not\equiv0$) and no constant mode. The constant mode of (Q6) is replaced by the spatially constant modes $P=(P_0,0,0,0)$, $P_0\in\frac\pi{n_0}(2\mathbb Z+1)$, on which
$$D'(P_0)=\Big[b^{-1}+\sum_{l_0=0}^{L-1}d_L(p_{l_0})^2\big(m+1-\cos p_{l_0}+i\gamma_0\sin p_{l_0}\big)^{-1}\Big]^{-1},\qquad p_{l_0}=\frac{P_0+2\pi l_0}L ;$$
the lowest ones are $P_0=\pm\pi/n_0$, and for fixed $L$, $b>0$, $m>-\gamma_{L,b}$, $m\ne0$: $\lim_{n_0\to\infty}D'(\pm\pi/n_0)=\frac{bm}{b+m}\mathbf 1_4$; for $m=0$ the limit is $0$.

*Proof.* $e^{ip_0N_0}=-1$ gives $T_0\psi_{p,v}=e^{ip_0}\psi_{p,v}$ across the seam. At $U=\mathbf 1$, $\Pi(X\leftarrow LX+r)=-1$ iff the path crosses the seam, i.e. iff $X_0=0$, $r_0<0$, and then $\psi_{p,v}(LX+r)=e^{ip_0N_0}e^{ip\cdot(LX+r)}v$ with unreduced $LX+r$; so $\Pi(X\leftarrow LX+r)\psi_{p,v}(LX+r)=e^{ip\cdot(LX+r)}v$ in all cases and $(Q\psi_{p,v})(X)=L^{-2}e^{iLp\cdot X}\prod_\mu\sum_{r_\mu\in I_h}e^{ip_\mu r_\mu}v$. $Q^T$: $\langle\psi_{p,v},Q^T\chi_{P,w}\rangle=L^2u_L(p)V_c\,\delta_{Lp\equiv P}\langle v,w\rangle$ and $\lVert\psi_{p,v}\rVert^2=L^4V_c\lVert v\rVert^2$. $\sum_lu_L(p_l)^2=1$ by (Q1.e) (or by $\sum_{l=0}^{L-1}e^{2\pi il(r-r')/L}=L\delta_{rr'}$ on $I_h$). $\hat D(p)^\dagger\hat D(p)=(m+\sum(1-\cos p_\mu))^2+\sum\sin^2p_\mu$ vanishes only if all $\sin p_\mu=0$ and $m=-\sum(1-\cos p_\mu)$; $p_0\ne0$ forces $p_0=\pi$, so $m\in\lbrace-2,-4,-6,-8\rbrace$. Then $D_W$ is invertible and (Q5f) gives $D'^{-1}\chi_{P,w}=\chi_{P,[b^{-1}+\sum_lu_L(p_l)^2\hat D(p_l)^{-1}]w}$. For $P_i=0$: $d_L(2\pi l_i/L)=\delta_{l_i,0}$. Limit: $p_{0}\to0$ gives $d_L\to1$, $\hat D\to m$; for $l_0\ne0$: $d_L(p_{l_0})\to\sin(\pi l_0)/(L\sin(\pi l_0/L))=0$ while $\hat D(p_{l_0})^{-1}$ stays bounded ($\sin(2\pi l_0/L)\ne0$ for $L$ odd); so $D'(P_0)^{-1}\to b^{-1}+m^{-1}$. For $m=0$: all summands are functions of $\gamma_0$, and $\lVert\hat D(p_0)^{-1}v\rVert=\lVert v\rVert/(2\lvert\sin(p_0/2)\rvert)\to\infty$ for every $v$, so every eigenvalue of $D'(P_0)^{-1}$ tends to $\infty$ in modulus. $\square$

## 8. (Q7) Comparison with the October step

**8.1 Data of the October step that must be paired with $Q$ (FORMAL pointers).**

| item | October | this note |
|---|---|---|
| ratio | `StepData.sizes : f = c * patch.L`, `ratio` (`Block.lean:22-25,30`); `Calendar.op m p` with `patch.L` = `block m`, `sizes := (oneStep m p).exact_size` (`History.lean:88-91`; `Scale.lean:78-79`) | $N_\mu=n_\mu L$, $L$ = `block m`, $n_\mu$ = `side m p` for all $\mu$ |
| $L$ | `block_odd`, `block_large : 3 ≤ block m` (`Scale.lean:30-31`); level dependent; `sameFactor`, `monotoneL` (`History.lean:99-100`) | $L\ge3$ odd; $B_L$, $\gamma_{L,b}$, $\mathsf M_{L,b}$ depend on $L$ = `block m` |
| centres | `Ratio.embed x = wrap f (count • lift x)` (`Subdivision.lean:29`) | $X\mapsto LX$ |
| blocks | `assemble (x,y) = embed x + wrap f (lift y)`, bijective (`Subdivision.lean:98-112`); `lift` $\in(-n/2,n/2]$ (`Site.lean:56-57`) | $B(X)=LX+I_h^4$ |
| coarse gauge frame | `gauge (t ∘ embed)` in `BlockControl.gauge` (`History.lean:126-128`) | $g_c=g\vert_{L\Lambda_c}$ of (Q1.b) |
| symmetry | `pull s (embed b) U`, `pull s b V` (`History.lean:122-125`), `affine s b x = s.act x + b`, `pull`, `travel_pull` (`Path.lean:145-148,160-161`) | $\phi=(R,a)$, $\phi^\ast$, $\phi_c^\ast$ of (Q1.c) with $R$ = `s`, $a$ = `b` |
| uniform block weight | `Small = box (L/2)` (`Patch.lean:55`), one factor of `weight` (`Patch.lean:85-88`) | weight $L^{-2}$ on $B(X)$ |
| time axis | `timeAxis = Fin.last 3` (`Index.lean:20`) | $\mu=0$; relabelling of axes |

**8.2 What remains different (pointers).**
1. Variables. `push β F V = ∫ U, density β U V • F U ∂(prior G f)` integrates link configurations only (`Block.lean:77-79`). $F$ takes values in a real normed space $X$ (`Block.lean:77-78`; `Push.lean:13`), and `push_integral` (`Push.lean:37-39`) is stated for complete $X$; the Grassmann algebra of $\chi$ over $\mathbb C$ is such a space (finite-dimensional). A case-insensitive search of the submitted Lean files outside `.lake` for `grassmann|fermion|pfaffian|majorana|berezin|gluino|spinor` has one hit, a comment (`YM/Maxwell/Wick.lean:10`).
2. Tags. `density β U V = ∑ t, likelihood U t * noise β (prediction U t) V` (`Block.lean:71-72`), `Choices = SitesChoice × BondChoice` (`:32-34`), frames depending on the tag off the branch `usesMin` (`Patch.lean:148-155`). $Q$ has no tag.
3. Support. $Q$: one block ($\ell^\infty$-radius $h$). Gauge kernel: patch of radius $(J+3)L$ (`Patch.lean:51`), weight = $J$-fold convolution of the uniform block weight (`Patch.lean:85-88`).
4. Paths. October frames use axis-ordered routes `route x y l`, `l : Order = Perm Axis` (`Box.lean:36-44`; `Patch.lean:102-106`). $Q$ uses all $M(r)$ shortest paths; the two families of paths from the centre coincide for every $r\in I_h^4$ iff $L=3$ (for $L\ge5$, $r=(2,1,0,0)$, the path with steps $e_0,e_1,e_0$ is not axis-ordered).
5. Lattice shape. October: all four sides equal, `side m p = period p * denominator m` with $4\mid$ `period p` and `denominator m` odd (`Site.lean:19`; `Scale.lean:33,55,67`), hence $n_\mu$ = `side m p` even (`side_four`, `Scale.lean:76`). Project: spatially periodic and temporally antiperiodic fermions (NOTE `gl:12-18`), three equal spatial periods (`13_wilson_interface.md` §1.1).
6. Symmetry group. `BlockControl.symmetric` holds for all `s : Signed` (`History.lean:122-125`). For fermions with a fixed thermal seam only $\varpi(0)=0$ preserves the spin structure, and the action carries $z_\phi$ (Q1.d); since $N_0$ is even in the October schedule, the time reflection fixing the origin always has $z_\phi\not\equiv1$ (Q1.d, item 1).
7. Isometry. $QQ^T\ne1$ off flat fields (Q1.e); NOTE `eb:18-22` uses $QQ^\dagger=1$, $QC^{-1}Q^T=C^{-1}$ for the forest average.
8. Uniformity in the level. $\gamma_{L,b}=\min(b,4/(L^3(L^2-1)))$ is not bounded below uniformly in $L$; under the hypothesis structure `Fits` the October `block m` is nondecreasing in $m$ (`sameFactor`, `monotoneL`, `mono`, `History.lean:99-101`).

**8.3 Consistency of a tag-independent $Q$ with the covariance of the October kernel.**

**Proposition (Q7). PROVED, conditional on the hypothesis (H).** (H): a function $\mathrm{dens}_\beta(U,V)$ of fine and coarse $SU(2)$ link fields on $\Lambda$, $\Lambda_c$ ($n_\mu$ all equal) satisfies the two identities of `BlockControl` (`History.lean:122-128`):
$$\mathrm{dens}_\beta(\phi^\ast U,\phi_c^\ast V)=\mathrm{dens}_\beta(U,V)\ \ \forall\phi=(R,a),\qquad\mathrm{dens}_\beta(U^{\mathsf h},V^{\mathsf h\vert_{L\Lambda_c}})=\mathrm{dens}_\beta(U,V)\ \ \forall\,\mathsf h:\Lambda\to SU(2).$$
(FORMAL: `Calendar.blocks_go`, `Covariant.lean:70-72`, states `BlockControl` for the October `density` under `Patch.Branches`; its proof was not re-derived here.) Put $\mathcal K_\beta(U,\lambda;V,\chi)=\mathrm{dens}_\beta(U,V)\,K(\chi,\lambda;U)$. Then:

(i) $\mathcal K_\beta(U^{\mathsf h},g\lambda;V^{\mathsf h_c},g_c\chi)=\mathcal K_\beta(U,\lambda;V,\chi)$, $g=\mathrm{Ad}\,\mathsf h$.

(ii) For $\varpi(0)=0$: $\mathcal K_\beta(\phi^\ast U,\hat\phi\lambda;\phi_c^\ast V,\hat\phi_c\chi)=\mathcal K_\beta(U,\lambda;V,\chi)$, and $\int d_C\chi\,F(\hat\phi_c\chi)=\int d_C\chi\,F(\chi)$, $\int d_C\lambda\,F(\hat\phi\lambda)=\int d_C\lambda\,F(\lambda)$.

(iii) For $\varpi(0)\ne0$: (ii) holds with $\hat\phi=S_R\otimes\phi^\ast$, $\hat\phi_c=S_R\otimes\phi_c^\ast$ and with $K$ on the left-hand side built from the seam $\phi^\ast s$ (antiperiodic direction $\varpi^{-1}(0)$).

Hence a single tag-independent $Q$ is consistent with the covariance of the October density under the gauge group and under the stabilizer of the time axis in the group of the maps $\phi$; no sum over tags is needed for $Q$, because its definition (block centre, all shortest paths, uniform weights) is invariant under every $\phi$. Under the remaining elements of `Signed` the product kernel is covariant only as a map between different spin structures.

*Proof.* (i) (Q1.b): $g_c\chi-Q(U^{\mathsf h})g\lambda=g_c(\chi-Q(U)\lambda)$ and $g_c^TC_cg_c=C_c$ ($g_c$ real orthogonal on colour). (ii) (Q1.d): $\hat\phi_c\chi-Q(\phi^\ast U)\hat\phi\lambda=\hat\phi_c(\chi-Q(U)\lambda)$ and $\hat\phi_c^TC_c\hat\phi_c=C_c$; $\int d\chi\,F(M\chi)=\det(M)\int d\chi\,F(\chi)$ and $\det\hat\phi_c=1$ by (P1) applied to $\hat\phi_c^TC_c\hat\phi_c=C_c$. (iii) (Q1.c). $\square$

## 9. Replay

`python3 -I -B verify_majorana_block.py` (numpy 2.2.6, seeds 20261125 and 20261126, 120 s). Index order ((site, colour), spin). $\Pi$ is built by the last-step recursion $\Pi(X\leftarrow x)=\sum_{\mu:r_\mu\ne0}\frac{\lvert r_\mu\rvert}{\lvert r\rvert_1}\Pi(X\leftarrow x-\operatorname{sgn}(r_\mu)e_\mu)W_{x-\operatorname{sgn}(r_\mu)e_\mu\to x}$ and compared with the explicit enumeration of all shortest paths (1266 paths per case; maximal deviation $5.6\times10^{-17}$; $L=5$: $3.5\times10^{-18}$). Pfaffians: Parlett–Reid elimination with pivoting (`pf_dense`), and its block form (`pf_blocked`, compared with `pf_dense` on a $1944\times1944$ case: $9.1\times10^{-13}$); results as (phase, $\log\lvert\cdot\rvert$). All quantities below are NUM.

**Spin matrices.** $\max\lvert C\gamma_\mu C^{-1}+\gamma_\mu^T\rvert=0$ and $\max\lvert C\gamma_\mu C^{-1}-\gamma_\mu^T\rvert=2$ for $\mu=0,1,2,3$ (the stated $C$ is antisymmetric and $C\gamma_\mu C^{-1}=-\gamma_\mu^T$); $\operatorname{Pf}(C)=-1$ ($4\times4$); $\max\lvert B\gamma_\mu B^{-1}-\overline{\gamma_\mu}\rvert=0$, $\lvert B^TCB-C\rvert=0$, $\det B=1$; tensor forms of Lemma 1.1: residual $0$; generator formulas for $S_R$ in (Q1.c): residual $2.2\times10^{-16}$.

**Path constant.** $\max_\ell\kappa(\ell)$ by exact rational enumeration: $27$, $375$, $2058$ for $L=3,5,7$ $=L^3(L^2-1)/8$.

**Cases.** G1: sides $(6,3,3,3)$, $\tau=5$ (seam inside the block $X_0=0$). G2: $(6,3,3,3)$, $\tau=1$ (block boundary). G3: $(3,3,3,6)$, $\tau=2$ (one coarse time slice; seam inside the block). P1: $(6,3,3,3)$, no seam. L5: $(5,5,5,5)$, $L=5$, $\tau=4$ (site and colour space only). $L=3$ except L5. Fields: $U=\mathbf 1$; near identity ($U=\exp(i\,0.2\,\xi\cdot\sigma/2)$, $\xi$ standard normal); Haar.

| case | field | $\lVert Q\rVert$ | $\lambda_{\min}(QQ^T)$ | $\lambda_{\min}\big(Q^TQ+B_L\sum(T_\mu-1)^T(T_\mu-1)-1\big)$ | smallest admissible $B$ |
|---|---|---|---|---|---|
| G1 | near identity | 0.945894 | 0.8215 | 12.26 | 0.9403 |
| G2 | near identity | 0.946724 | 0.8145 | 11.87 | 0.9796 |
| G3 | near identity | 0.946598 | 0.8394 | 29.87 | 0.8460 |
| G1 | Haar | 0.642915 | 0.2861 | 73.32 | 0.3533 |
| G2 | Haar | 0.600981 | 0.2717 | 74.62 | 0.3525 |
| G3 | Haar | 0.622615 | 0.2909 | 73.16 | 0.3512 |
| G1 | $U=\mathbf 1$ | 1.000000 | 1.0000 | 7.061 | 1.0000 |
| P1 | $U=\mathbf 1$ | 1.000000 | 1.0000 | $1.0\times10^{-13}$ | — |
| L5 | $U=\mathbf 1$ | 1.000000 | 1.0000 | 142.2 | 2.6180 |
| L5 | near identity | 0.883658 | 0.7598 | 214.4 | 1.7187 |
| L5 | Haar | 0.348183 | 0.1035 | 1025 | 0.3645 |

$\lvert QQ^T-1\rvert_{\max}\le6.7\times10^{-16}$ at $U=\mathbf 1$ (G1 with the seam inside a block, P1, L5).

**(Q4), (Q5).** Columns: $\lambda_{\min}(\operatorname{Re}L_{\rm op})$; $m+\gamma_{L,b}$; $\lVert L_{\rm op}^{-1}\rVert$; $(m+\gamma_{L,b})^{-1}$; $\log\lvert\cdot\rvert$ of $\operatorname{Pf}(C_fL_{\rm op})/\operatorname{Pf}(C_f)$, $\operatorname{Pf}(C_fD_W)/\operatorname{Pf}(C_f)$, $\operatorname{Pf}(C_cD')/\operatorname{Pf}(C_c)$; their signs.

| case | field | $m$ | $b$ | $\lambda_{\min}$ | $m+\gamma$ | $\lVert L_{\rm op}^{-1}\rVert$ | bound | $\log$ Pf $L_{\rm op}$ | $\log$ Pf $D_W$ | $\log$ Pf $D'$ | signs |
|---|---|---|---|---|---|---|---|---|---|---|---|
| G1 | near id. | 0.05 | 1 | 0.73560 | 0.06852 | 1.0948 | 14.595 | 1357.6874 | 1349.4030 | −8.2844 | +,+,+ |
| G1 | near id. | −0.01 | 1 | 0.67560 | 0.00852 | 1.1609 | 117.391 | 1343.1125 | 1334.7648 | −8.3477 | +,+,+ |
| G1 | near id. | −0.005 | 0.01 | 0.23455 | 0.00500 | 2.0027 | 200.000 | 1336.0759 | 1335.9893 | −55.3486 | +,+,+ |
| G2 | near id. | 0.05 | 1 | 0.73507 | 0.06852 | 1.1123 | 14.595 | 1357.4331 | 1349.2904 | −8.1428 | +,+,+ |
| G2 | near id. | −0.01 | 1 | 0.67507 | 0.00852 | 1.1813 | 117.391 | 1342.8479 | 1334.6506 | −8.1973 | +,+,+ |
| G3 | near id. | 0.05 | 1 | 0.64165 | 0.06852 | 1.0669 | 14.595 | 1367.0231 | 1362.7365 | −4.2866 | +,+,+ |
| G3 | near id. | −0.01 | 1 | 0.58165 | 0.00852 | 1.1228 | 117.391 | 1352.9751 | 1348.7121 | −4.2630 | +,+,+ |
| G1 | Haar | 0.05 | 1 | 1.46297 | 0.06852 | 0.5970 | 14.595 | 1361.3969 | 1359.8139 | −1.5830 | +,+,+ |
| G1 | Haar | −0.01 | 1 | 1.40297 | 0.00852 | 0.6175 | 117.391 | 1346.9371 | 1345.3183 | −1.6188 | +,+,+ |
| G1 | Haar | −0.005 | 0.01 | 1.36977 | 0.00500 | 0.6342 | 200.000 | 1346.5519 | 1346.5346 | −55.2794 | +,+,+ |
| G2 | Haar | 0.05 | 1 | 1.46645 | 0.06852 | 0.5966 | 14.595 | 1360.8788 | 1359.4110 | −1.4678 | +,+,+ |
| G2 | Haar | −0.01 | 1 | 1.40645 | 0.00852 | 0.6172 | 117.391 | 1346.3956 | 1344.8949 | −1.5007 | +,+,+ |
| G3 | Haar | 0.05 | 1 | 1.46745 | 0.06852 | 0.5958 | 14.595 | 1361.8914 | 1360.2314 | −1.6600 | +,+,+ |
| G3 | Haar | −0.01 | 1 | 1.40745 | 0.00852 | 0.6164 | 117.391 | 1347.4514 | 1345.7538 | −1.6976 | +,+,+ |
| G1 | $U=\mathbf 1$ | 0.05 | 1 | 0.76132 | 0.06852 | 1.0516 | 14.595 | 1358.3406 | 1349.1383 | −9.2023 | +,+,+ |
| P1 | $U=\mathbf 1$ | 0.05 | 1 | 0.55000 | 0.06852 | 1.1386 | 14.595 | 1358.1959 | 1337.4217 | −20.7743 | +,+,+ |
| P1 | $U=\mathbf 1$ | −0.005 | 0.01 | 0.00500 | 0.00500 | 200.0000 | 200.000 | 1310.7274 | 1310.6976 | −55.2918 | +,+,+ |

Maxima over the 17 rows (dimensions $12V=1944$ fine, $12V_c=24$ coarse):

| check | maximal residual |
|---|---|
| $\tfrac12(D_W+D_W^\dagger)-m-\tfrac12\sum(T_\mu-1)^\dagger(T_\mu-1)$ | $1.8\times10^{-15}$ |
| antisymmetry of $C_fD_W$, $C_fL_{\rm op}$, $C_cD'$ | $0$, $3.5\times10^{-18}$, $1.3\times10^{-15}$ |
| $\overline{L_{\rm op}}-B_fL_{\rm op}B_f^{-1}$, $\overline{D'}-B_cD'B_c^{-1}$ | $0$, $8.9\times10^{-16}$ |
| imaginary part of the phases of the three Pfaffian ratios | $4.1\times10^{-16}$ |
| (Q5d), phase / $\log$ | $9.5\times10^{-15}$ / $1.6\times10^{-12}$ |
| $b^{6V_c}\operatorname{Pf}(C_c)\operatorname{Pf}(C_fD_W)=\operatorname{Pf}(C_fL_{\rm op})\operatorname{Pf}(C_cD')$, phase | $9.5\times10^{-15}$ |
| $b^{12V_c}\det D_W=\det L_{\rm op}\det D'$, sign / $\log$ | $1.4\times10^{-14}$ / $2.9\times10^{-11}$ |
| $\operatorname{Pf}^2=\det$ for $L_{\rm op}$, $D_W$ | $2.3\times10^{-11}$, $5.5\times10^{-12}$ |
| $D'(b^{-1}+QD_W^{-1}Q^T)-1$ (condition number of $D_W\le1333$) | $1.3\times10^{-13}$ |

**Sign of the identity outside the window** (sides $(3,3,3,3)$, $\tau=2$, Haar links, $b=1$, masses chosen between consecutive real eigenvalue pairs of $D_W(0)$; all Pfaffians with the pivoted routine):

| sample | $m$ | $\nu(m)$ | sign Pf $D_W$ | sign Pf $L_{\rm op}$ | sign Pf $D'$ | residual phase / $\log$ | $\sigma_{\min}(L_{\rm op})$ |
|---|---|---|---|---|---|---|---|
| 0 | −2.9611 | 0 | + | + | + | $4.1\times10^{-14}$ / $1.5\times10^{-13}$ | $5.8\times10^{-3}$ |
| 0 | −3.1312 | 1 | − | − | + | $4.1\times10^{-13}$ / $1.3\times10^{-12}$ | $3.0\times10^{-4}$ |
| 0 | −3.3013 | 2 | + | + | + | $2.3\times10^{-14}$ / $2.7\times10^{-14}$ | $2.9\times10^{-3}$ |
| 1 | −3.6238 | 0 | + | + | + | $1.5\times10^{-14}$ / $4.9\times10^{-14}$ | $5.8\times10^{-3}$ |
| 1 | −3.7796 | 1 | − | − | + | $2.1\times10^{-13}$ / $3.8\times10^{-13}$ | $7.8\times10^{-4}$ |
| 1 | −3.9355 | 2 | + | + | + | $4.1\times10^{-14}$ / $1.1\times10^{-13}$ | $4.4\times10^{-3}$ |

(Signs of the ratios to $\operatorname{Pf}(C)$; $\operatorname{Pf}(C_f)=-1$ here, $3V=243$. The sign of $\operatorname{Pf}(C_fD_W)/\operatorname{Pf}(C_f)$ equals $(-1)^{\nu(m)}$ in all rows, as in (Q5g). No sampled background with $m>-\gamma_{L,b}$ has a negative ratio.)

**(Q1) covariances** (maxima over the 8 cases G1–G3, P1; 24 symmetry tests, 22 of them with $\varpi(0)=0$):

| check | maximal residual |
|---|---|
| $\mathrm{Ad}(\mathsf hU\mathsf h'^{-1})$ against $g\,\mathrm{Ad}(U)g'^T$ | $5.6\times10^{-16}$ |
| $Q[W^g]-g_cQ[W]g^T$, $g=$ (random sign) $\times\,\mathrm{Ad}$(Haar) | $9.7\times10^{-17}$ |
| $D_W[W^g]-gD_W[W]g^T$ | $3.6\times10^{-15}$ |
| $S_R(\varrho_\nu\gamma_{\varpi(\nu)})-\gamma_\nu S_R$; $S_R^TCS_R-C$ | $1.3\times10^{-14}$; $1.1\times10^{-14}$ |
| $Q[\phi^\ast W]\phi^\ast-\phi_c^\ast Q[W]$ | $2.8\times10^{-17}$ |
| $D_W[\phi^\ast W](S_R\otimes\phi^\ast)-(S_R\otimes\phi^\ast)D_W[W]$ | $6.5\times10^{-15}$ |
| $Q(\phi^\ast U)\hat\phi-\hat\phi_cQ(U)$ (fixed seam) | $3.9\times10^{-17}$ |
| $D_W(\phi^\ast U)\hat\phi-\hat\phi D_W(U)$ (fixed seam) | $6.5\times10^{-15}$ |
| $\hat\phi^TC_f\hat\phi-C_f$, $\hat\phi_c^TC_c\hat\phi_c-C_c$ | $1.1\times10^{-14}$ |
| $D'(\phi^\ast U)\hat\phi_c-\hat\phi_cD'(U)$ at $(m,b)=(0.05,1)$ | $1.4\times10^{-15}$ |

Elements tested. Sides $(6,3,3,3)$: [time reflection, spatial 3-cycle, reflection of axis 2, $a=0$] (number of sites with $z_\phi=-1$: 135 for $\tau=5$, 81 for $\tau=1$); [time translation by $L$] (81, 81); [time reflection and translation by $L$] (54 for $\tau=5$; 0 for $\tau=1=h$, as in (Q1.d) item 1). Sides $(3,3,3,6)$: [time reflection, transposition of axes 1,2, reflection of axis 3] (108); [translation by $L$ along axis 3] (0); [transposition of axes 0 and 1 with a reflection] (link-field form (Q1.c) only: the seam moves to axis 1). In the 19 tests with a seam and $\varpi(0)=0$ the seam of $\phi^\ast s$ sits at $\tau'$ and $z_\phi$ agrees with the closed formula of (Q1.d) up to a global sign.

**(Q6).** Sides $(6,3,3,3)$, $U=\mathbf 1$, no seam: $\lvert D'\iota_c-\frac{bm}{b+m}\iota_c\rvert_{\max}\le3.0\times10^{-15}$ for $(m,b)\in\lbrace(0.05,1),(-0.01,1),(0.3,0.5),(0,1),(-0.005,0.01)\rbrace$; $\lvert Q\iota_f-L^2\iota_c\rvert_{\max}=1.6\times10^{-14}$; central difference of $\mathsf M_{3,1}$ at $m=0$ with step $10^{-4}$: $3.00000003$ ($\mathsf M'(0)=3$; the exact difference quotient is $3/(1-10^{-8})$). Sides $(9,3,3,3)$, $U=\mathbf 1$, $\tau=8$: $\lvert D'\chi_{P,w}-\chi_{P,D'(P_0)w}\rvert_{\max}\le1.8\times10^{-15}$ for $P_0\in\lbrace\pi/3,\pi,5\pi/3\rbrace$, $m\in\lbrace0.05,-0.01,0\rbrace$, $b=1$. Formula of (Q6′) alone, $L=3$, $m=0.05$, $b=1$: $\lVert D'(\pi/n_0)-\frac{bm}{b+m}\rVert=0.430,\ 0.118,\ 0.0297,\ 0.00742,\ 0.00186$ for $n_0=2,8,32,128,512$.

## 10. Status of the statements

| id | proved here | hypotheses | change with respect to the proposed statement |
|---|---|---|---|
| Q1 | (Q1.a)–(Q1.e) | arbitrary $O(3)$ link field; (Q1.d): $W=s\,\mathrm{Ad}\,U$, $\varpi(0)=0$ | $QQ^T=1$ at $U=\mathbf 1$ for every seam position; in general only $0\le QQ^T\le1$; lattice covariance of the fixed spin structure only for $\varpi(0)=0$ and with the sign $z_\phi$ |
| Q2 | $\lVert Q\rVert\le1$ | arbitrary link field | none |
| Q3 | $A_L=1$, $B_L=L^3(L^2-1)/8$ | arbitrary link field | constants fixed; $B_L$ not optimal |
| Q4 | $\gamma_{L,b}=\min(b,4/(L^3(L^2-1)))$ | arbitrary link field, $m\in\mathbb R$, $b>0$ | value of $\gamma_{L,b}$ fixed |
| Q5 | (a)–(g), $c_b=b^{-6V_c}$ | (b)–(d), (f): $L_{\rm op}$ invertible; positivity: $m>-\gamma_{L,b}$ | normalization by $\operatorname{Pf}(C)$ of each space; unnormalized form (d) |
| Q6 | (Q6), (Q6′) | $U=\mathbf 1$; $L_{\rm op}$ invertible; (Q6′): in addition $\hat D(p_l)$ invertible (both hold for $m>-\gamma_{L,b}$) | antiperiodic time: modes $P_0\in\frac\pi{n_0}(2\mathbb Z+1)$, formula for $D'(P_0)$ |
| Q7 | Proposition (Q7) | conditional on (H) = the two identities of `BlockControl` | covariance under all of `Signed` only between different spin structures |

Not proved here: a Poincaré constant of order $L^2$; a lower bound for $\operatorname{Re}L_{\rm op}$ uniform in $L$; any property of compositions of $Q$ over several levels; any statement about the October density beyond the Lean statements cited. No milestone status is asserted.
