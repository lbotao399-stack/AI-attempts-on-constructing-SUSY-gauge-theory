# Filled states: transfer, insertions and the matter estimates of one step

**Purpose.** The notes `n1/research/overlap_adjoint_20261205/overlap_*.md` cite, for some steps, numbers §§116–121 of a manuscript of November 2026. This file replaces these citations. We did not see that manuscript. Every statement below was reconstructed from the way the notes *use* it. The table in §12 says for each citation where the proof is now. §13 lists what is not proved here.

**Status.** Statements called Lemma, Proposition or Theorem are proved here, under the hypotheses written in them. Three groups of facts are quoted, always at the place of use:

* the free gluino filter (F1)–(F3) of §5, proved in `overlap_schedule_bands_dec26.md`;
* the gauge inputs (G1) and (G3) of §7, proved in `proofs/gauge/{predictor,linear-flow}.md`, and (G2), which is a hypothesis below the top level (§13, item 1);
* published theorems, with reference.

**Contents.** 1 Filled states. 2 Transfer. 3 Exact composition with insertions, and supports. 4 Contraction of a coarse filled state with a fine one. 5 One step in a slowly varying field, uniformly in the level. 6 Slots, norms and sums. 7 The stationary rows. 8 The first level. 9 Two open slots, the wave factor and the coupling. 10 The screening sum. 11 Instruction field and cells. 12 Table. 13 Open points.

## 0. Conventions

**Lattices.** Levels $s=0,\dots,N$, with $N$ the finest. The step $s+1\to s$ has an odd ratio $L=L_{s+1}$ and the smoothing index $j=J_{s+1}$. The torus of level $s$ has $n_s$ sites per side and $n_{s+1}=Ln_s$. Distances on a lattice are measured in the maximum norm. "Fine" means level $s+1$, "coarse" means level $s$. The coarse site $y$ is the centre $Ly$ of a cell of $L^4$ fine sites. Coarse objects carry a prime.

**One particle.** $\mathfrak h$ is the space of functions on the sites with values in $\mathbb C^4\otimes\mathbb C^3$ (spin, colour). $\Gamma=\gamma_5$ is real and diagonal, $P_\pm=\frac12(1\pm\Gamma)$, $\mathfrak h_\pm=P_\pm\mathfrak h$. $\mathcal J$ is a real spin matrix with

```math
\mathcal J^2=-1,\qquad\mathcal J^{T}=-\mathcal J,\qquad\mathcal J\Gamma=\Gamma\mathcal J,\qquad C=-\mathcal J\Gamma,\quad C^{-1}=\mathcal J\Gamma .
```

The antiunitary map $Ju=\mathcal J\bar u$ has $J^2=-1$ and commutes with $\Gamma$. A matrix that commutes with $J$ is called *quaternionic*. Adjoint transports are real, so gauge covariant averages of the gluino act as real matrices on sites and colour and as $1$ on spin. We call such matrices *spin-blind*. They commute with $\Gamma$, $\mathcal J$ and $J$. The Hermitian Wilson matrix $H(U)$ is quaternionic.

**Fock space.** $\mathfrak F=\bigwedge\mathfrak h$, $a^\dagger(x)v=x\wedge v$, $a(y)=a^\dagger(y)^\dagger$, so that $a(y)a^\dagger(x)+a^\dagger(x)a(y)=\langle y,x\rangle$. For the unit vectors $e_i$ we write $a_i,a_i^\dagger$. $\bigwedge B$ is the map $x_1\wedge\dots\wedge x_k\mapsto Bx_1\wedge\dots\wedge Bx_k$.

**Constants.** The order of choices is: index $j$, exponents; then $L$; then the slot weight $h$; then a lower bound on the reference coupling $x_s$; then the number of sites. $C_j,c_j$ depend on the first item only. $C_L,c_L$ (written $C_j',c_j'$ in the article) may also depend on $L$ and $h$. No constant depends on $s$, $N$ or the period. Constants may change from line to line.

## 1. Filled states

### 1.1 Definition

**Lemma 1.1.** (a) Let $\mathcal N\subset\mathfrak h$ have dimension $r$ and let $v\in\mathfrak F$ have degree $r$ and satisfy $a^\dagger(u)v=0$ for all $u\in\mathcal N$. Then $v$ is a multiple of $u_1\wedge\dots\wedge u_r$ for any basis of $\mathcal N$.
(b) A subspace that is invariant under $J$ has even dimension and an orthonormal *paired* basis $u_1,-Ju_1,u_2,-Ju_2,\dots$. The vector

```math
\Psi_{\mathcal N}=(u_1\wedge-Ju_1)\wedge(u_2\wedge-Ju_2)\wedge\cdots
```

does not depend on the paired basis.
(c) If $B$ is a quaternionic linear map between two spaces with paired bases of equal length, its determinant in these bases is $\ge0$, and it is $>0$ if $B$ is invertible.

*Proof.* (a) Extend $u_1,\dots,u_r$ to a basis and expand $v$ in wedge monomials. $u_1\wedge v=0$ says that every monomial contains $u_1$, and so on. (b) $\langle u,Ju\rangle=\langle J Ju,Ju\rangle=-\langle u,Ju\rangle=0$, by antiunitarity. So a unit vector $u$ spans with $Ju$ a two-dimensional invariant space, and its orthogonal complement in $\mathcal N$ is invariant. Two paired bases differ by a unitary matrix that commutes with $J$, an element of the group $Sp(r/2)$. This group is connected and $\det$ takes the values $\pm1$ on it, because $\det B=\overline{\det B}$ for quaternionic $B$. So the determinant is one. (c) The invertible quaternionic matrices form a connected group (polar decomposition), $\det$ is real and nonzero on it and one at $1$. Limits give $\ge0$. $\square$

For an orthogonal projection $P$ that commutes with $J$ we write $\Psi_P=\Psi_{\operatorname{ran}P}$, and $\Omega_+=\Psi_{P_+}$. Then $a^\dagger(u)\Psi_P=0$ for $u\in\operatorname{ran}P$ and $a(w)\Psi_P=0$ for $w\in\ker P$. By Lemma 1.1(a) these relations determine $\Psi_P$ up to a factor.

### 1.2 The components of a state

Put

```math
X_i=\sum_k\bigl[(P_+\mathcal J)_{ik}\,a_k^\dagger+(P_-)_{ik}\,a_k\bigr],\qquad
X_i^\dagger=\sum_k\bigl[(P_+\mathcal J)_{ik}\,a_k+(P_-)_{ik}\,a_k^\dagger\bigr]. \tag{1.1}
```

**Lemma 1.2.** $X_iX_k+X_kX_i=0$, $X_iX_k^\dagger+X_k^\dagger X_i=\delta_{ik}$, $X_i\Omega_+=0$. The vectors $X^\dagger_{i_1}\cdots X^\dagger_{i_k}\Omega_+$, $i_1<\dots<i_k$, are an orthonormal basis of $\mathfrak F$. With $Y_i:=X_i-(C^{-1}X^\dagger)_i$ one has $Y=a+\mathcal Ja^\dagger$ (as columns) and $Y_iY_k+Y_kY_i=0$.

*Proof.* The first anticommutator is $P_+\mathcal JP_-^{T}+P_-(P_+\mathcal J)^{T}=0$, since $\mathcal J$ commutes with $\Gamma$. The second is $P_+\mathcal J\mathcal J^{T}P_++P_-=1$. $X_i\Omega_+$ contains $a^\dagger$ of vectors in $\mathfrak h_+$ and $a$ of vectors in $\mathfrak h_-$. The basis property is the usual consequence of these relations and of $\dim\mathfrak F=2^{\dim\mathfrak h}$. Next $C^{-1}X^\dagger=\mathcal J\Gamma(P_+\mathcal Ja+P_-a^\dagger)=-P_+a-\mathcal JP_-a^\dagger$, which gives $Y$. The last anticommutator is $-(C^{-1})_{ki}-(C^{-1})_{ik}=0$. $\square$

The *degree* of a vector is its degree in the $X^\dagger$. It counts missing particles of positive chirality and present particles of negative chirality. For a state $v$ let

```math
\Phi(v;\eta)=\sum_{k\ge0}\frac1{k!}\sum_{i_1,\dots,i_k}\eta_{i_1}\cdots\eta_{i_k}\,\langle\Omega_+,X_{i_1}\cdots X_{i_k}v\rangle ,\tag{1.2}
```

with Grassmann variables $\eta_i$. By Lemma 1.2 $v\mapsto\Phi(v;\cdot)$ is injective, and unitary if the monomials of the exterior algebra are orthonormal.

### 1.3 The Grassmann integral is a filled state

**Proposition 1.3.** Let $F$ be Hermitian and quaternionic with $F^2=1$. Put $P=\frac12(1+F)$ and $D=\frac12(1+\Gamma F)$. Orient the integral by $\int d\lambda\,e^{\frac12\lambda^TC\lambda}=1$. Then $CD$ is antisymmetric and

```math
\int d\lambda\;e^{\frac12\lambda^{T}CD\lambda+\eta^{T}\lambda}=e^{\frac12\eta^{T}C^{-1}\eta}\;\Phi(\Psi_P;\eta), \tag{1.3}
```

```math
\int d\lambda\,(f_1^T\lambda)\cdots(f_k^T\lambda)\,e^{\frac12\lambda^TCD\lambda}=i^k\,\bigl\langle\Omega_+,(f_1^TY)\cdots(f_k^TY)\Psi_P\bigr\rangle . \tag{1.4}
```

$D$ may have zero modes. The order of the factors is the same on both sides.

*Proof.* *Antisymmetry.* $FJ=JF$ means $F\mathcal J=\mathcal J\bar F$, so $\bar F=-\mathcal JF\mathcal J$. Since $C\Gamma F=-\mathcal JF$ and $(\mathcal JF)^T=F^T\mathcal J^T=-\bar F\mathcal J=\mathcal JF\mathcal J\mathcal J=-\mathcal JF$, the claim follows.

*Equation of the left side.* Write $Z(\eta)$ for it. $0=\int d\lambda\,\partial_{\lambda_i}(\cdots)$ gives $(CD\,\partial_\eta)_iZ=\eta_iZ$. The operators $(CD\partial_\eta)_i-\eta_i$ are $\dim\mathfrak h$ linearly independent elements of the Clifford algebra generated by $\partial_\eta,\eta$, and they anticommute, because $CD$ is antisymmetric. Their common kernel is therefore one-dimensional (this is Lemma 1.1(a) after a linear canonical transformation). $Z\ne0$, since the Berezin integral with source is injective. Put $Z=e^{\frac12\eta^TC^{-1}\eta}\Phi$. The equation for $\Phi$ is

```math
\bigl[(1+\Gamma F)\,\partial_\eta-(1-\Gamma F)\,C^{-1}\eta\bigr]\Phi=0 . \tag{1.5}
```

*Equation of the right side.* The defining relations of $\Psi_P$ are $P\mathcal Ja^\dagger\Psi_P=0$ and $(1-P)a\Psi_P=0$ as columns; for the first one uses $P^T=\bar P=-\mathcal JP\mathcal J$. The sum of the two is $[(a+\mathcal Ja^\dagger)-F(a-\mathcal Ja^\dagger)]\Psi_P=0$. By Lemma 1.2 $a+\mathcal Ja^\dagger=X-C^{-1}X^\dagger$, and a direct computation gives $\mathcal Ja^\dagger-a=\Gamma(X+C^{-1}X^\dagger)$. Hence

```math
\bigl[(1+F\Gamma)X-(1-F\Gamma)C^{-1}X^\dagger\bigr]\Psi_P=0 .
```

$\Psi_P$ has even degree. For even $v$, (1.2) and Lemma 1.2 give $\Phi(X_iv;\eta)=-\partial_{\eta_i}\Phi(v;\eta)$ and $\Phi(X_i^\dagger v;\eta)=\eta_i\Phi(v;\eta)$. So $\Phi_0:=\Phi(\Psi_P;\cdot)$ satisfies $[(1+F\Gamma)\partial_\eta+(1-F\Gamma)C^{-1}\eta]\Phi_0=0$. Let $\nu=\operatorname{rank}P-\operatorname{rank}P_+$. Every monomial of $\Phi_0$ has (number of $\eta$ of positive chirality) minus (number of negative chirality) equal to $-\nu$. So $\Phi_0(i\Gamma\eta)=i^{-\nu}\Phi_0(\eta)$. Insert $i\Gamma\eta$ for $\eta$ in the equation of $\Phi_0$ and multiply by $\Gamma$ from the left. The result is (1.5). By uniqueness $Z=c_F\,e^{\frac12\eta^TC^{-1}\eta}\Phi_0$ with a number $c_F\neq0$.

*The constant for $\nu=0$.* If $D$ is invertible, $\eta=0$ gives $\operatorname{Pf}(CD)=c_F\langle\Omega_+,\Psi_P\rangle$, with $\operatorname{Pf}(C)=1$. The overlap is the determinant of the compression of $P$, a quaternionic map, so it is $\geq0$ and its square is $\det_{\mathfrak h_+}(P_+PP_+)$. On the other hand $D^\dagger D=\frac14(2+\Gamma F+F\Gamma)$ commutes with $\Gamma$ and equals $P_+PP_+$ on $\mathfrak h_+$ and $P_-(1-P)P_-$ on $\mathfrak h_-$. These have the same determinant, because they are the squared cosines of the angles between two subspaces and between their complements. Hence $\operatorname{Pf}(CD)^2=\det D=\det_{\mathfrak h_+}(P_+PP_+)$ (note $\det D\ge0$ by Lemma 1.1(c)), and $c_F=\pm1$. $D$ is invertible exactly if $\operatorname{ran}P$ is a graph over $\mathfrak h_+$. These graphs form a real vector space, the constant is continuous on it and equals one at $F=\Gamma$. So $c_F=1$. The graphs are dense among the quaternionic subspaces of this dimension and both sides are continuous in $P$. So $c_F=1$ whenever $\nu=0$.

*The constant in general.* Two subspaces $\operatorname{ran}P$, $\mathfrak h_+$ that are invariant under $J$ split $\mathfrak h$ into an orthogonal sum of $J$-invariant pieces, on each of which either $\Gamma$ and $F$ are both constant, or both have trace zero. Both sides of (1.3) are multiplicative over such a sum and invariant under quaternionic unitary matrices that commute with $\Gamma$. Pieces of trace zero have $\nu=0$. If $\Gamma=F$ on a two-dimensional piece, then $D=1$, $\Phi_0=1$ and $Z=e^{\frac12\eta^TC^{-1}\eta}$. If $\Gamma=-1$, $F=1$, take $\mathcal J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$. Then $D=0$, $C=\mathcal J$, $\int\lambda_1\lambda_2=1$ and $Z=-\eta_1\eta_2$. Also $\Psi=e_1\wedge e_2$, $X_i=a_i$, and $\Phi_0=\eta_1\eta_2\langle0|a_1a_2a_1^\dagger a_2^\dagger|0\rangle=-\eta_1\eta_2$. If $\Gamma=1$, $F=-1$, then $C=-\mathcal J$, $\int\lambda_1\lambda_2=-1$, $Z=\eta_1\eta_2$, $\Psi=1$, $X_1=a_2^\dagger$, $X_2=-a_1^\dagger$ and $\Phi_0=\eta_1\eta_2\langle e_1\wedge e_2,a_1^\dagger a_2^\dagger\rangle=\eta_1\eta_2$. On the last two pieces $e^{\frac12\eta^TC^{-1}\eta}$ acts as $1$. So $c_F=1$ always.

*Words.* Let $\zeta_1,\dots,\zeta_k$ be further Grassmann variables and $\eta=\sum\zeta_lf_l$. The even elements $\zeta_lf_l^T\lambda$ commute, so $\prod_le^{\zeta_lf_l^T\lambda}=e^{\eta^T\lambda}$. The same holds for $\zeta_lf_l^TY$ by Lemma 1.2. Put $\mathsf A=i\eta^TX$, $\mathsf B=-i\eta^TC^{-1}X^\dagger$. Their commutator is the number $[\mathsf A,\mathsf B]=\eta^TC^{-1}\eta$, and $\langle\Omega_+,\mathsf B\,\cdot\rangle=0$. So $\langle\Omega_+,e^{i\eta^TY}v\rangle=\langle\Omega_+,e^{\mathsf B}e^{\mathsf A}v\rangle e^{\frac12[\mathsf A,\mathsf B]}=e^{\frac12\eta^TC^{-1}\eta}\langle\Omega_+,e^{i\eta^TX}v\rangle$. For even $v$ only even $k$ contribute, $(\eta^TX)^k=(-1)^{k(k-1)/2}\eta_{i_1}\cdots\eta_{i_k}X_{i_1}\cdots X_{i_k}$ and $i^k(-1)^{k(k-1)/2}=1$. Therefore

```math
\langle\Omega_+,e^{i\eta^TY}v\rangle=e^{\frac12\eta^TC^{-1}\eta}\,\Phi(v;\eta)\qquad(v\text{ even}). \tag{1.6}
```

Compare the coefficients of $\zeta_1\cdots\zeta_k$ in (1.3) and (1.6). $\square$

**Consequence.** The density at the finest level is $\rho_N(U)=w_N(U)\Psi_{P(U)}$ with the plaquette weight $w_N$ and $P(U)=\frac12(1+\operatorname{sgn}H(U))$. Every word of gluino fields is a word in $Y$ between $\langle\Omega_+|$ and $\rho_N$, also on gauge fields where $\langle\Omega_+,\Psi_P\rangle=0$. The constant in (1.3) does not depend on the gauge field.

## 2. The transfer of a state

Let $S:\mathfrak h\to\mathfrak h'$ be spin-blind (for example a gauge covariant average), or a complex multiple of such a matrix. Define $\mathcal C_S:\mathfrak F\to\mathfrak F'$ by linearity and

```math
\mathcal C_S\,X^\dagger_{k_1}\cdots X^\dagger_{k_l}\Omega_+=(S^TX'^\dagger)_{k_1}\cdots(S^TX'^\dagger)_{k_l}\Omega'_+,\qquad(S^TX'^\dagger)_k=\sum_iS_{ik}X'^\dagger_i . \tag{2.1}
```

This is well defined, since the $X^\dagger$ generate an exterior algebra.

**Proposition 2.1.** (a) $\mathcal C_SX_k^\dagger=(S^TX'^\dagger)_k\mathcal C_S$ and $X'_i\,\mathcal C_S=\mathcal C_S\,(SX)_i$.
(b) $\langle\Omega'_+,\mathcal C_Sv\rangle=\langle\Omega_+,v\rangle$ for **every** $v\in\mathfrak F$.
(c) $\mathcal C_{S'}\mathcal C_S=\mathcal C_{S'S}$, and $\Phi(\mathcal C_Sv;\eta)=\Phi(v;S^T\eta)$.
(d) On vectors of degree $n$ the norm of $\mathcal C_S$ is at most $\lVert S\rVert^n$. In particular $\lVert\mathcal C_S\rVert\le1$ if $\lVert S\rVert\le1$.
(e) For real $S$, with $x_\pm\in\mathfrak h_\pm$ and $z_\pm\in\mathfrak h'_\pm$,

```math
a^\dagger(z_+)\mathcal C_S=\mathcal C_Sa^\dagger(S^\dagger z_+),\quad a(Sx_+)\mathcal C_S=\mathcal C_Sa(x_+),\quad
a(z_-)\mathcal C_S=\mathcal C_Sa(S^\dagger z_-),\quad a^\dagger(Sx_-)\mathcal C_S=\mathcal C_Sa^\dagger(x_-).
```

(f) For a number $\zeta$, $\mathcal C_{e^{\zeta/2}}$ multiplies the degree $n$ by $e^{\zeta n/2}$. It equals $e^{\frac\zeta2\dim\mathfrak h_+}\bigwedge e^{-\zeta A_0}$ with $A_0=P_+-\frac12$, and it is entire in $\zeta$.
(g) For even $v$,

```math
\langle\Omega'_+,e^{i\eta^TY'}\mathcal C_Sv\rangle=e^{\frac12\eta^T(1-SS^T)C^{-1}\eta}\,\langle\Omega_+,e^{i(S^T\eta)^TY}v\rangle . \tag{2.2}
```

*Proof.* (a) The first relation is the definition. Both sides of the second vanish on $\Omega_+$, and both have the anticommutator with $X_k^\dagger$, respectively $(S^TX'^\dagger)_k$, equal to $S_{ik}$. Induct on the degree. (b) $\mathcal C_S$ preserves the degree, $\mathcal C_S\Omega_+=\Omega_+'$, and $\langle\Omega_+,\cdot\rangle$ vanishes on positive degrees. (c) The first identity is the definition. The second follows from (a) and (b). (d) In the basis of Lemma 1.2 $\mathcal C_S$ is $\bigwedge S$ (complex coefficients, matrix $S$ acting on the index). The norm of $\bigwedge^nS$ is a product of $n$ singular values. (e) Insert (1.1) into (a) and separate the chiralities. $S$ commutes with $\mathcal J$ and $S^T=S^\dagger$. (f) The degree is $\dim\mathfrak h_+-N_++N_-$ with the particle numbers $N_\pm$. (g) By (1.6) and (c) the left side is $e^{\frac12\eta^TC^{-1}\eta}\Phi(v;S^T\eta)$. Apply (1.6) to $\Phi(v;S^T\eta)$ and use $SC^{-1}S^T=SS^TC^{-1}$. $\square$

(g) says that the coarse field is $S\lambda$ plus an independent Gaussian Grassmann field with covariance $(1-SS^T)C^{-1}$. For a complex multiple of $S$ relations (a)–(d), (f), (g) hold as stated. In (e) the complex number is then carried linearly, *without* conjugation, on both chiralities, because $\mathcal C_S$ is linear in $X'^\dagger S$.

**Lemma 2.2 (averages).** Let $\mathsf w$ be the law of the sum of $m\ge1$ independent uniform points of the centred cube of side $L$, and let $S(y,x)=L^{3/2}\,\mathsf w(x-Ly)\,T(y,x)$, where $T(y,x)$ is an average of orthogonal adjoint transports with signs. Then $\sum_x\lVert S(y,x)\rVert\le L^{3/2}$, $\sum_y\lVert S(y,x)\rVert\le L^{-5/2}$ and $\lVert S\rVert\le L^{-1/2}$.

*Proof.* $\sum_x\mathsf w(x-Ly)=1$. One factor of the convolution is uniform modulo $L$, hence so is $\mathsf w$, and $\sum_y\mathsf w(x-Ly)=L^{-4}$. The operator norm is at most the geometric mean of the two sums (Schur). $\square$

## 3. Exact composition with insertions

This section contains what the notes use under the names "Proposition 118.6" (order of insertions, transfer of a product) and "Lemma 118.7" (supports). The notes ask for three things. An insertion made at any level can be moved through the remaining steps without changing the integral. The order of operators and the shared random variables are kept. A local insertion stays local, and distant insertions factorize.

### 3.1 The step

**Definition 3.1.** A *local block law* for the step $t\to t-1$ consists of

* (K1) a probability law $\mathbb P_t$ of auxiliary variables $\tau=(\tau_x)$ attached to fine sites (trees, repairs, orders of axes). For some $c_2$, the restrictions of $\tau$ to finitely many sets with mutual distances larger than $c_2L$ are independent;
* (K2) a kernel $k(V,U,\tau)=\prod_bk_b(V,U_b,\tau)$, a product over coarse links $b$, with $k_b\ge0$ measurable and $\int dU_b\,k_b(V,U_b,\tau)=1$ for all $V,\tau$ (Haar measure);
* (K3) a spin-blind matrix $S=S(V,U,\tau)$ with $\lVert S\rVert\le1$, measurable in its arguments;
* (K4) a radius $c_1$. $k_b$ reads $V,\tau$ only within distance $c_1L$ of $Lb$. The row $S(y,\cdot)$ vanishes outside the ball of radius $c_1L$ about $Ly$, and it reads only $V,\tau$ in this ball and $U_b$ with $b$ within distance $c_1$ of $y$.

The step maps an integrable $\rho:V\mapsto\rho(V)\in\mathfrak F_t$ to

```math
(\mathsf B\rho)(U)=\int dV\,\mathbb E_\tau\,k(V,U,\tau)\,\mathcal C_{S(V,U,\tau)}\,\rho(V). \tag{3.1}
```

The gauge block of the article has this form. The normalized weight of a coarse link around its predictor is $k_b$.

**Theorem 3.2 (composition).** Let $\rho_N$ be integrable. For $s\le t\le N$ let $A_t=A_t(U_t)$ be bounded measurable functions with values in the operators on $\mathfrak F_t$. Put $\rho^A_N=A_N\rho_N$ and $\rho^A_{t-1}=A_{t-1}\,\mathsf B_t\rho^A_t$. Let

```math
d\mu=dU_N\prod_{t=s+1}^N\mathbb P_t(d\tau_t)\,k_t(U_t,U_{t-1},\tau_t)\,dU_{t-1}.
```

(a) With one and the same history $(U_N,\tau_N,U_{N-1},\dots,U_s)$ in all factors,

```math
\int dU_s\langle\Omega_+,\rho_s^A(U_s)\rangle=\int d\mu\;\bigl\langle\Omega_+,A_s\,\mathcal C_{S_{s+1}}A_{s+1}\,\mathcal C_{S_{s+2}}\cdots\mathcal C_{S_N}A_N\,\rho_N(U_N)\bigr\rangle ,\tag{3.2}
```

and the integral converges absolutely, with the bound $\prod_t\sup\lVert A_t\rVert\int\lVert\rho_N\rVert$.
(b) The value is linear in each $A_t$. If $A_t=1$ for all $t<t_0$, it equals $\int dU_{t_0}\langle\Omega_+,\rho^A_{t_0}(U_{t_0})\rangle$. In particular $\int dU_s\langle\Omega_+,\rho_s\rangle$ does not depend on $s$.
(c) If in some steps $S$ is replaced by another matrix $\widetilde S$ with (K3) and no insertion follows at a coarser level, the value does not change.

*Proof.* $\lVert\mathcal C_S\rVert\le1$ by Proposition 2.1(d) and $\mu$ has total mass one. So Fubini's theorem applies to the iterated definition, which gives (3.2) and the bound. In (b) use $\langle\Omega_+,\mathcal C_{S_{t}}v\rangle=\langle\Omega_+,v\rangle$, which holds for every $v$, and integrate $U_s,\tau_{s+1},U_{s+1},\dots$ in this order with (K2). For (c) the same property holds for $\widetilde S$. $\square$

**Remark.** (b) uses no division by $\langle\Omega_+,\rho\rangle$ and no positivity. It holds for vectors $v$ of any particle number and on gauge fields where the vacuum component is zero. (c) is the reason why the notes may use an auxiliary average for the comparison state inside the original expectation, after all measured words.

### 3.2 Moving an insertion to the fine level

Let $\mathcal X_t$ be the algebra of finite sums of *insertions* $A(U)=f(U)X_{i_1}\cdots X_{i_k}$ with bounded measurable $f$.

**Lemma 3.3 (reduction).** For every polynomial $Q$ in $X,X^\dagger$ with coefficients depending on $U$ there is exactly one $R(Q)\in\mathcal X_t$ (antisymmetric coefficients) with $\langle\Omega_+,Qv\rangle=\langle\Omega_+,R(Q)v\rangle$ for all $v$. $R$ is computed by moving every $X_i^\dagger$ to the left. It produces only contractions $\delta_{ik}$ between indices that occur in $Q$. For a word in $Y$ the contraction of $Y_i\cdots Y_k$, in this order, is $(C^{-1})_{ik}$, which is local at one site.

*Proof.* $\langle\Omega_+,X_i^\dagger\,\cdot\rangle=0$ by Lemma 1.2. Uniqueness follows because the functionals $\langle\Omega_+,X_{i_1}\cdots X_{i_k}\cdot\rangle$, $i_1<\dots<i_k$, are linearly independent. The contraction is the anticommutator of $X_i$ and $-(C^{-1}X^\dagger)_k$, that is $-(C^{-1})_{ki}=(C^{-1})_{ik}$. $\square$

**Theorem 3.4 (transfer of an insertion).** For $A=\sum f\,X'_{i_1}\cdots X'_{i_k}\in\mathcal X_{t-1}$ put

```math
(\mathsf B^*A)(V)=\int dU\,\mathbb E_\tau\,k(V,U,\tau)\sum f(U)\,(SX)_{i_1}\cdots(SX)_{i_k}\in\mathcal X_t . \tag{3.3}
```

(a) $\displaystyle\int dU\langle\Omega_+,A(U)(\mathsf B\rho)(U)\rangle=\int dV\langle\Omega_+,(\mathsf B^*A)(V)\,\rho(V)\rangle$ for every integrable $\rho$. In particular one may take $\rho=A_t\rho_t$ with an operator insertion $A_t$ at the fine level. Then the coarser insertion stands to the left of the finer one.
(b) $\mathsf B^*$ is linear, $\mathsf B^*1=1$, and $\sup\lvert\mathsf B^*f\rvert\le\sup\lvert f\rvert$ for functions $f$ of the links. If $\sum_x\lvert S(i,x)\rvert\le q$ for all rows, the sum of the absolute values of the coefficients of $\mathsf B^*A$ is at most $q^k$ times that of $A$ in degree $k$.
(c) For a word in the fields $\lambda'=Y'$ the transfer is: replace $\lambda'_i$ by $(S\lambda)_i+\zeta_i$ and take the mean over the independent Gaussian Grassmann field $\zeta$ with covariance $(1-SS^T)C^{-1}$, inside the integral over $U$ and $\tau$.

*Proof.* (a) By Proposition 2.1(a), $X'_{i_1}\cdots X'_{i_k}\mathcal C_S=\mathcal C_S(SX)_{i_1}\cdots(SX)_{i_k}$. By (b) there $\mathcal C_S$ disappears against $\langle\Omega_+|$. Fubini. (b) is clear from $k\ge0$ and $\int dU\,k=1$. (c) is (2.2). $\square$

### 3.3 Supports

An insertion $A\in\mathcal X_t$ has *support* in a set $X$ of sites if its coefficient reads only links with both ends in $X$ and all its indices $i_1,\dots,i_k$ sit at sites of $X$. For $X\subset\Lambda_{t-1}$ let $X^\uparrow\subset\Lambda_t$ be the set of sites within distance $2c_1L$ of $LX$.

**Theorem 3.5 (supports and factorization).** (a) If $A$ has support $X$, then $\mathsf B^*A$ has support $X^\uparrow$.
(b) Let $A^1,\dots,A^r\in\mathcal X_{t-1}$ have supports $X^1,\dots,X^r$, and let the distances between the sets $(X^q)^\uparrow$ be larger than $c_2L$. Then

```math
\mathsf B^*(A^1A^2\cdots A^r)=\mathsf B^*(A^1)\,\mathsf B^*(A^2)\cdots\mathsf B^*(A^r) \tag{3.4}
```

exactly. The same holds for words in the fields $\lambda'$.
(c) In general $\mathsf B^*(A^1\cdots A^r)$ is one insertion with support $\bigcup_q(X^q)^\uparrow$. It is the mean of the product of the substituted factors over one common choice of $(U,\tau)$. For $r=2$ the difference of the two sides of (3.4) vanishes if the distance is larger than $c_2L$. Its coefficient sum is at most $2q^{k_1+k_2}$ times the product of the coefficient sums.
(d) Under all steps from level $s$ to level $t$ a support of radius $R$ goes over into a support of radius at most $M_{s,t}(R+3c_1)$, where $M_{s,t}=\prod_{u=s+1}^tL_u$. In physical units $a_t=a_s/M_{s,t}$ the radius grows by at most $3c_1a_s$, whatever the number of steps. (3.4) holds for the composed transfer if the distances of the original supports are larger than $(6c_1+2c_2)$ sites of level $s$.

*Proof.* (a) $f(U)$ reads $U_b$ with $b\subset X$, and $S(i,\cdot)$, $i\in X$, reads $U_b$ with $b$ within $c_1$ of $X$. All other factors $k_b$ integrate to one by (K2). The remaining $k_b$ and the rows read $V,\tau$ within $2c_1L$ of $LX$ by (K4), and the new slots lie there too. (b) After the integration of the unused $U_b$ the integrand is a product of $r$ factors. Different factors contain different variables $U_b$, because two sets of coarse links with a common element would give a common site of the sets $(X^q)^\uparrow$. So at fixed $V,\tau$ the integral over $U$ is the product of $r$ functions of $(V,\tau)$, and the $q$th function reads $\tau$ in $(X^q)^\uparrow$. By (K1) the mean over $\tau$ is the product of the means. The order of the $X$-factors is the given one. For words in $\lambda'$ there are in addition contractions $((1-SS^T)C^{-1})_{ik}$ between different supports. They vanish, since $i,k$ are different sites and the rows $S(i,\cdot)$, $S(k,\cdot)$ have disjoint supports. (c) The first part is (3.3). The bound is Theorem 3.4(b) for each of the two terms. (d) One step maps the radius $R$ to $L(R+2c_1)$. Iteration gives $M_{s,t}\bigl(R+2c_1\sum_{i\ge0}3^{-i}\bigr)=M_{s,t}(R+3c_1)$. If two supports have distance $d$ at level $s$, then by the same computation the enlarged supports after the step to level $u$ have distance at least $M_{s,u}(d-6c_1)$. This exceeds $c_2L_u$ at every step if $d-6c_1>2c_2$. $\square$

**How the notes use this.** Products of fields, currents, stress tensors, measured links and polygons at one or several levels are insertions $A_t$ in (3.2). Order: (3.2) and Theorem 3.4(a). Common randomness for overlapping reads, also at coinciding positions: the single history in (3.2) and Theorem 3.5(c). Support in physical units: Theorem 3.5(d). An odd insertion is made even by a Grassmann parameter; (3.4) keeps the order, so no sign convention is needed. What happens when an insertion at a *fine* level is integrated together with the interaction is a statement about clusters. It is Proposition 6.6.

## 4. Contraction of a coarse filled state with a fine one

Here $S:\mathfrak h\to\mathfrak h'$ is spin-blind and real. Put $\mathfrak K=\mathfrak h_+\oplus\mathfrak h'_-$ and

```math
A_F:\mathfrak h\to\mathfrak K,\ A_Fu=(u_+,Su_-),\qquad A_G:\mathfrak h'\to\mathfrak K,\ A_Gz=(S^\dagger z_+,z_-). \tag{4.1}
```

For $\kappa\in\mathfrak K$ this gives $A_F^\dagger\kappa=(\kappa_+,S^\dagger\kappa_-)$ and $A_G^\dagger\kappa=(S\kappa_+,\kappa_-)$. Let $[\,\cdot\,]$ denote the coefficient of the volume element, defined by paired bases.

**Lemma 4.1.** $[\mathcal C_Sv\wedge w]_{\mathfrak h'}=[(\textstyle\bigwedge A_F)v\wedge(\bigwedge A_G)w]_{\mathfrak K}$ for $v\in\bigwedge\mathfrak h$, $w\in\bigwedge\mathfrak h'$. Moreover

```math
\mathcal C_Sa^\dagger(x)=a^\dagger(z)\mathcal C_S\ \text{ if }A_Fx=A_Gz,\qquad \mathcal C_Sa(A_F^\dagger\kappa)=a(A_G^\dagger\kappa)\mathcal C_S\ \text{ for }\kappa\in\mathfrak K. \tag{4.2}
```

*Proof.* (4.2) is Proposition 2.1(e), written for both chiralities. For the first claim let $v=\Omega_+$. Then $\bigwedge A_F\Omega_+$ is the volume element of $\mathfrak h_+$. Both sides are the coefficient of the volume element of $\mathfrak h'_-$ in $w$. Now assume the claim for $v$ and all $w$. If $y\in\mathfrak h_-$, then $\mathcal C_Sa^\dagger(y)v=Sy\wedge\mathcal C_Sv$ and $A_Fy=A_G(Sy)$. Move this vector to the right to $w$ on both sides. If $x\in\mathfrak h_+$, then $\mathcal C_Sa(x)v=a(Sx)\mathcal C_Sv$. An operator $a(\cdot)$ is an antiderivation and maps products of top degree plus one, which are zero, to zero. So $a(Sx)$ can be moved to $w$. On $\mathfrak K$ one has $a((x,0))\bigwedge A_F=\bigwedge A_F\,a(A_F^\dagger(x,0))=\bigwedge A_Fa(x)$ and $a((x,0))\bigwedge A_G=\bigwedge A_Ga(Sx)$, and the same step applies. The signs agree, because the degrees of $\mathcal C_Sv$ and $v$ differ by $\dim\mathfrak h_+-\dim\mathfrak h_+'$, which is even. Vectors of the form $a(x)\cdots a^\dagger(y)\cdots\Omega_+$ span $\mathfrak F$. $\square$

Let $P,P'$ be orthogonal projections on $\mathfrak h,\mathfrak h'$ that commute with $J$. Let $G=(1-P)GP$ be quaternionic, $B=1+G$ and $\mathcal N=B\operatorname{ran}P$. Consider

```math
\mathsf A:\operatorname{ran}P\oplus\ker P'\to\mathfrak K,\qquad \mathsf A(u,w)=A_FBu+A_Gw . \tag{4.3}
```

The two spaces have equal dimension if and only if $\operatorname{rank}P-\dim\mathfrak h_+=\operatorname{rank}P'-\dim\mathfrak h'_+$. Put $\Lambda=\det\mathsf A$ in paired bases, and $\Lambda=0$ if the dimensions differ. By Lemma 1.1(c) $\Lambda\ge0$ and $\log\Lambda=\frac12\operatorname{Tr}\log\mathsf A\mathsf A^\dagger$ if $\Lambda\neq0$.

**Theorem 4.2.** (a) $\langle\Psi_{P'},\mathcal C_S\bigwedge B\,\Psi_P\rangle=\Lambda$.
(b) Let $\mathsf A$ be invertible and write $\mathsf A^{-1}=(K,T)$ with $K:\mathfrak K\to\operatorname{ran}P$, $T:\mathfrak K\to\ker P'$. Put

```math
\mathsf Y=-TA_GP',\qquad M=BKA_F,\qquad E_h=BKA_G,\qquad E_p^\dagger=TA_F . \tag{4.4}
```

Then $\mathcal C_S\bigwedge B\,\Psi_P=\Lambda\bigwedge(1+\mathsf Y)\Psi_{P'}$, and $E_h=E_hP'$.
(c) Let $c_1,\dots,c_d$ be operators, each of the form $a^\dagger(x)$ or $a(y)$. Then $\mathcal C_Sc_1\cdots c_d\bigwedge B\,\Psi_P$ is the sum over all sets of disjoint ordered pairs of the following products. A pair $a^\dagger(x)\cdots a(y)$ in this order gives $\langle y,Mx\rangle$. A pair $a(y)\cdots a^\dagger(x)$ gives $\langle y,(1-M)x\rangle$. An unpaired $a^\dagger(x)$ becomes $a^\dagger(E_p^\dagger x)$, an unpaired $a(y)$ becomes $a(E_h^\dagger y)$, in the original order, acting on $\Lambda\bigwedge(1+\mathsf Y)\Psi_{P'}$. The sign is that of the permutation that brings the pairs together. Pairs of equal type do not occur.
(d) If $B$ is replaced by $(1+\zeta\Delta)B$, then at $\zeta=0$: $\partial\log\Lambda=\operatorname{Tr}M\Delta$ and $\partial\mathsf Y=E_p^\dagger\Delta E_h$.

*Proof.* (a) By Lemma 4.1 with $w=\Psi_{\ker P'}$ the scalar product is $[\bigwedge(A_FB)\Psi_P\wedge\bigwedge A_G\Psi_{\ker P'}]$, the determinant of $\mathsf A$. (b) Let $v=\bigwedge B\,\Psi_P$. The identity $\mathsf A\mathsf A^{-1}=1$ reads $A_FBK+A_GT=1$. For $z=p'+\mathsf Yp'$ with $p'\in\operatorname{ran}P'$ it gives $A_Gz=A_Gp'-A_GTA_Gp'=A_FBKA_Gp'\in A_F\mathcal N$. The vector $\bigwedge A_Fv$ is a multiple of the filled state of $A_F\mathcal N$. So $[\mathcal C_Sv\wedge z\wedge w]=[\bigwedge A_Fv\wedge A_Gz\wedge\bigwedge A_Gw]=0$ for all $w$, and $a^\dagger(z)\mathcal C_Sv=0$. The degree of $\mathcal C_Sv$ is $\operatorname{rank}P-\dim\mathfrak h_++\dim\mathfrak h'_+=\operatorname{rank}P'$. By Lemma 1.1(a) $\mathcal C_Sv$ is a multiple of $\bigwedge(1+\mathsf Y)\Psi_{P'}$. The factor follows from (a) and $\langle\Psi_{P'},\bigwedge(1+\mathsf Y)\Psi_{P'}\rangle=1$. For $w\in\ker P'$, $\mathsf A(0,w)=A_Gw$ gives $KA_Gw=0$.
(c) $Mx\in\mathcal N$, so $a^\dagger(Mx)v=0$. Also $A_F(1-M)x=A_Fx-A_FBKA_Fx=A_GTA_Fx$, so by (4.2) $\mathcal C_Sa^\dagger((1-M)x)=a^\dagger(E_p^\dagger x)\mathcal C_S$. For $n\in\mathcal N$, $n=Bu$, we have $KA_FBu=u$, so $Mn=n$ and $\langle(1-M^\dagger)y,n\rangle=0$. Hence $a((1-M^\dagger)y)v=0$. And $M^\dagger y=A_F^\dagger K^\dagger B^\dagger y$, so by (4.2) $\mathcal C_Sa(M^\dagger y)=a(A_G^\dagger K^\dagger B^\dagger y)\mathcal C_S=a(E_h^\dagger y)\mathcal C_S$. Split $c_1$ into the part that passes through $\mathcal C_S$ and the part that annihilates $v$. Anticommute the second part to the right through $c_2,\dots,c_d$. The anticommutators are $\langle y,Mx\rangle$ and $\langle(1-M^\dagger)y,x\rangle=\langle y,(1-M)x\rangle$, and zero for equal types. Induct on $d$. (d) $\partial\log\det\mathsf A=\operatorname{Tr}KA_F\Delta B=\operatorname{Tr}\Delta BKA_F$. The derivative of the state is $\mathcal C_S\sum_ka^\dagger(\Delta e_k)a(e_k)v$, and by (c) this is $\{\operatorname{Tr}M\Delta+\sum_ka^\dagger(E_p^\dagger\Delta e_k)a(E_h^\dagger e_k)\}\mathcal C_Sv$. The second term is the derivative of $\bigwedge(1+\mathsf Y)$ in the direction $E_p^\dagger\Delta E_h$, which maps $\operatorname{ran}P'$ to $\ker P'$. $\square$

**Corollary 4.3 (wave factor).** Replace $S$ by $S_\zeta=e^{\zeta/2}S$ and let $A_{F,\zeta},A_{G,\zeta}$ be (4.1) with $S^\dagger$ replaced by $e^{\zeta/2}S^\dagger$ (no conjugation of $\zeta$). Theorem 4.2 holds with these matrices, for complex $\zeta$ and as long as $\mathsf A_\zeta$ is invertible. All quantities are holomorphic in $\zeta$.

*Proof.* For real $\zeta$ this is Theorem 4.2. Both sides of each identity are polynomials or rational functions of $e^{\zeta/2}$. $\square$

If $\operatorname{ran}P'$ is the unperturbed output and $\mathsf Y=0$ at $\zeta=0$, Proposition 2.1(c),(f) gives the derivative: the output state is multiplied by $\bigwedge e^{-\zeta A_0}$, so $\partial_\zeta\mathsf Y=-(1-P')A_0P'=-(1-P')P_+P'$ and $\partial_\zeta\log\Lambda=\frac12\dim\mathfrak h'_+-\operatorname{Tr}P'A_0P'$.

**Lemma 4.4 (particles and holes).** Exchange the chiralities in (4.1), and replace $(P,G,P')$ by $(1-P,-G^\dagger,1-P')$. Then $\Lambda$ does not change and $\mathsf Y$ becomes $-\mathsf Y^\dagger$.

*Proof.* Let $\widetilde A_F,\widetilde A_G$ be the matrices with exchanged chiralities. $(u,z)$ lies in $\mathcal Z=\ker(A_F,-A_G)$ if $u_+=S^\dagger z_+$ and $z_-=Su_-$. $(\tilde u,\tilde z)$ lies in $\widetilde{\mathcal Z}=\ker(\widetilde A_F,-\widetilde A_G)$ if $\tilde u_-=S^\dagger\tilde z_-$ and $\tilde z_+=S\tilde u_+$. Then $\langle\tilde z,z\rangle=\langle\tilde u_+,S^\dagger z_+\rangle+\langle S^\dagger\tilde z_-,u_-\rangle=\langle\tilde u,u\rangle$. The graph of $\mathsf Y$ over $\operatorname{ran}P'$ is $\mathcal N'=\{z:(u,z)\in\mathcal Z,u\in\mathcal N\}$. Its analogue $\widetilde{\mathcal N}'$ is built from $\mathcal N^\perp=(1-G^\dagger)\ker P$. So $\widetilde{\mathcal N}'\perp\mathcal N'$, and the dimensions are complementary. This is the claim for $\mathsf Y$. For $\Lambda$: the row spaces of $(A_F,-A_G)$ and of $(\widetilde A_F,\widetilde A_G)$ in $\mathfrak h\oplus\mathfrak h'$ are orthogonal complements of each other, since $\langle A_F^\dagger\kappa,\widetilde A_F^\dagger\tilde\kappa\rangle=\langle S^\dagger\kappa_-,\tilde\kappa_-\rangle+\langle\kappa_+,S^\dagger\tilde\kappa_+\rangle=\langle A_G^\dagger\kappa,\widetilde A_G^\dagger\tilde\kappa\rangle$. By Jacobi's identity for complementary minors (Horn–Johnson, *Matrix Analysis*, 2nd ed., §0.8.4) the moduli of the two determinants, on $\mathcal N\oplus\ker P'$ and on its orthogonal complement $\mathcal N^\perp\oplus\operatorname{ran}P'$, have the ratio of the volumes of the rows. The volumes are $\det(A_FA_F^\dagger+A_GA_G^\dagger)^{1/2}=\det_{\mathfrak h_+}(1+S^\dagger S)^{1/2}\det_{\mathfrak h'_-}(1+SS^\dagger)^{1/2}$ and the same with exchanged chiralities. They are equal, because $S$ is spin-blind. The volumes of $B$ on $\operatorname{ran}P$ and of $1-G^\dagger$ on $\ker P$ are both $\det(1+G^\dagger G)^{1/2}$. Both determinants are $\ge0$. $\square$

A reflection of an axis acts on spin by a matrix that anticommutes with $\Gamma$ and maps $H$ to $-H$. So it maps the data $(P,P')$ to complementary ones. Lemma 4.4 shows that $\Lambda$ is invariant under all signed permutations of the axes, and that a graph transforms under a reflection $R$ as $G\mapsto-RG^\dagger R^\dagger$, consistently at both levels.

## 5. One step in a slowly varying field, uniformly in the level

### 5.1 The free data

Fix a step $s+1\to s$ with $L=L_{s+1}$, $j=J_{s+1}\ge3$ and $m=j-1$. The fine momenta over the coarse momentum $p$ are $q_l=(p+2\pi l)/L$ with centred $l\in(\mathbb Z/L)^4$. We use the following facts for $U=1$. Proofs: `overlap_schedule_bands_dec26.md`, §§2–3 (growing index; the case of a constant index is `overlap_occupied_bands_dec24.md`, §§1–3, and `overlap_order_kernels_dec26.md`, §2), and the proposition on the exact filter in Section 4 of the article. Here $\lvert l\rvert$ is the maximum norm.

* **(F1)** The average $S$ of Lemma 2.2 multiplies the alias $l$ by a real number $t_l(p)$. $t_l$ is analytic for $\lvert\operatorname{Im}p_\mu\rvert\le\kappa_j$, with $\lvert t_0\rvert\ge c_jL^{-1/2}$ and $\lvert t_l\rvert\le C_jL^{-1/2}\prod_\mu(1+\lvert l_\mu\rvert)^{-m}$.
* **(F2)** The free projections $P_s(p)$, $s=0,\dots,N$, are orthogonal for real $p$, quaternionic, analytic and bounded by $C_j$ in the strip $\lvert\operatorname{Im}p_\mu\rvert\leq\kappa_j$. $P_s(0)=P_-$. For $s=N$ this is the projection of the free Wilson matrix $H$, which has a spectral gap.
* **(F3)** For $p\ne0$ the range of $P_s(p)$ is a graph $\{(f,\mathsf X_s(p)f):f\in\mathfrak h_+\}$ with $\mathsf X_s^\dagger\mathsf X_s=\lvert v_s\rvert^2$ a number. $\lVert\mathsf X_{s+1}(q_l)\rVert\le C_jL/\lvert l\rvert$ for $l\ne0$, in the strip. The projections reproduce themselves: $\mathsf X_s(p)=\sum_lt_l^2\,\mathsf X_{s+1}(q_l)$.

Put $\mathsf X^\times=\sum_{l\ne0}t_l^2\mathsf X_{s+1}(q_l)$. By (F1), (F3) $\lVert\mathsf X^\times\rVert\le C_j$, without a power of $L$.

**Lemma 5.1 (free augmented inverse).** Let $P=P_{s+1}$, $P'=P_s$, $G=0$. The matrix $\mathsf A$ of (4.3) is invertible at every real $p$, including $p=0$, $\lVert\mathsf A^{-1}\rVert\le C_jL$, and $\mathsf Y=0$.

*Proof.* Let $p\neq0$ and $\mathsf A(u,w)=(\kappa_+^l,\kappa_-)$. In components

```math
u_+^l+t_lw_+=\kappa_+^l,\qquad \sum_lt_lu_-^l+w_-=\kappa_-,\qquad u_-^l=\mathsf X(q_l)u_+^l,\qquad w_+=-\mathsf X_s^\dagger w_- .
```

Eliminate $u^l$ for $l\ne0$. With $r=\kappa_--\sum_{l\ne0}t_l\mathsf X(q_l)\kappa_+^l$ the second equation becomes $t_0u_-^0+w_--\mathsf X^\times w_+=r$. Since $t_0u_-^0=t_0\mathsf X(q_0)\kappa_+^0-t_0^2\mathsf X(q_0)w_+$ and $t_0^2\mathsf X(q_0)=\mathsf X_s-\mathsf X^\times$, this is $w_--\mathsf X_sw_+=r-t_0\mathsf X(q_0)\kappa_+^0$. The left side is $(1+\lvert v_s\rvert^2)w_-$ by (F3), and $\lvert w\rvert=(1+\lvert v_s\rvert^2)^{1/2}\lvert w_-\rvert$. The Cauchy–Schwarz inequality and $\sum_{l\neq0}t_l^2\lVert\mathsf X(q_l)\rVert^2\le C_jL$ give $\lvert r\rvert\le C_j\sqrt L\lvert\kappa\rvert$. Also $\lVert t_0\mathsf X(q_0)\rVert\le\lvert t_0\rvert^{-1}(\lvert v_s\rvert+C_j)\le C_j\sqrt L(1+\lvert v_s\rvert)$. Hence $\lvert w\rvert\le C_j\sqrt L\lvert\kappa\rvert$. Then $u_+=\kappa_+-tw_+$ has norm at most $C_j\lvert\kappa\rvert$, because $\sum_lt_l^2\le C_j/L$. For $l\ne0$, $\lvert u^l_-\rvert\le C_jL\lvert u_+^l\rvert$. Finally $u_-^0=t_0^{-1}(r-w_-+\mathsf X^\times w_+)$ is at most $C_jL\lvert\kappa\rvert$. So $\mathsf A$ is injective. The dimensions agree, since both ranks equal those of $P_+$. At $p=0$ all projections are continuous, and the bound passes to the limit. For $z=(f,\mathsf X_sf)\in\operatorname{ran}P'$ the vector $u^l=t_l(f,\mathsf X(q_l)f)$ lies in $\operatorname{ran}P$ and $A_Fu=(t_lf,\mathsf X_sf)=A_Gz$. So $TA_Gz=0$. $\square$

**Lemma 5.2 (free ends).** In the free case, for $z=(z_+,z_-)$,

```math
(E_hz)_l=t_l\,(z_+,\mathsf X(q_l)z_+)\quad(z\in\operatorname{ran}P'),\qquad(E_pz)_l=t_l\,(-\mathsf X(q_l)^\dagger z_-,z_-)\quad(z\in\ker P').
```

In the strip, $\lVert(E)_l(p)\rVert\le C_j\sqrt L\,(1+\lvert l\rvert)^{-1}\prod_\mu(1+\lvert l_\mu\rvert)^{-m}$ for both ends (continued as $E_hP'$, $E_p(1-P')$). For every product $\nabla^i$ of $i\le j-2$ fine differences

```math
\sup_x\sum_ye^{\kappa_j\lvert x/L-y\rvert/2}\lVert\nabla^iE(x,y)\rVert\le C_jL^{-\frac32-i},\qquad
\sup_y\sum_xe^{\kappa_j\lvert x/L-y\rvert/2}\lVert\nabla^iE(x,y)\rVert\le C_jL^{\frac52-i}. \tag{5.1}
```

*Proof.* The first formula was found at the end of the last proof, since $E_h z=BKA_Gz=u$. For the second, let $z\in\ker P'$ and $e_l=t_l(-\mathsf X(q_l)^\dagger z_-,z_-)$. Then $e\in\ker P$. It equals $A_F^\dagger\kappa$ with $\kappa=(-t_l\mathsf X(q_l)^\dagger z_-,z_-)$, and $A_G^\dagger\kappa=(-\sum t_l^2\mathsf X(q_l)^\dagger z_-,z_-)=z$. So for $(u,w)\in\operatorname{ran}P\oplus\ker P'$ we get $\langle\kappa,\mathsf A(u,w)\rangle=\langle e,u\rangle+\langle z,w\rangle=\langle z,w\rangle$, that is $\kappa=T^\dagger z$ and $e=A_F^\dagger T^\dagger z=E_pz$. For the bound with $l\ne0$ use (F1), (F3). For $l=0$ and $z\in\operatorname{ran}P'$, $t_0^2\mathsf X(q_0)z_+=z_--\mathsf X^\times z_+$ is bounded by $C_j\lvert z\rvert$. Divide by $\lvert t_0\rvert\ge c_jL^{-1/2}$. These identities continue analytically if $z=P'(p)z_0$. The other end is the same with adjoints. The kernel is

```math
E(x,y)=L^{-2}\int_{[-\pi,\pi]^4}\frac{dp}{(2\pi)^4}\,e^{-ip\cdot y}\sum_le^{iq_l\cdot x}E_l(p),
```

where $L^{-2}$ is the normalization of the alias basis. The integrand is $2\pi$-periodic in $p$ after summation over $l$. A difference multiplies the term $l$ by at most $C(1+\lvert l\rvert)/L$. The sum over $l$ of $(1+\lvert l\rvert)^{i-1}\prod_\mu(1+\lvert l_\mu\rvert)^{-m}$ converges if $m-(i-1)\ge2$. This gives $C_jL^{-2+\frac12-i}$ for each entry. Shifting the contour by $\pm i\kappa_j$ in the direction of the largest component of $x/L-y$ gives the factor $e^{-\kappa_j\lvert x/L-y\rvert}$. Sum over $y$, or over $x$, of which there are $L^4$ in a cell. On a torus the kernels are the periodizations, with the signs of the boundary condition. $\square$

### 5.2 Quasi-local kernels

We consider matrices with rows and columns labelled by fine sites and coarse sites. A coarse site $y$ is placed at $Ly$, and distances are measured in fine units. The arguments are a fine link field $W$ and a coarse link field $U$. A ball is *$\delta$-good* if in it all plaquettes satisfy $\lVert1-W_p\rVert\le\delta$, and every coarse link in it differs in norm by at most $\delta$ from the product of $W$ along the straight path.

**Definition 5.3.** Fix $R_0\in\mathbb N$ and $0<\delta\le1$. A *quasi-local kernel* is a sequence $K=(k_\rho)_{\rho\ge0}$. $k_\rho(x,y;W,U)$ is a matrix that is defined if the ball $B_\rho(x)$ is $\delta$-good, depends only on links in this ball, is $R_0$ times continuously differentiable, and vanishes unless $d(x,y)\le\rho$. For a function $f$ of the links let $\lvert f\rvert_{(\delta)}=\sum_{k\le R_0}\frac{\delta^k}{k!}\sup\lvert\partial_{\xi_1}\cdots\partial_{\xi_k}f\rvert$, where the supremum is over good fields and over left invariant directions with $\lvert\xi_{i,e}\rvert\le1$ for all links $e$. Put

```math
\lvert\!\lvert\!\lvert K\rvert\!\rvert\!\rvert_a=\sum_\rho e^{a\rho}\max\Bigl\{\sup_x\sum_y\lvert k_\rho(x,y)\rvert_{(\delta)},\ \sup_y\sum_x\lvert k_\rho(x,y)\rvert_{(\delta)}\Bigr\} .
```

Its value is the matrix $\sum_\rho k_\rho$. Products are defined by $(K_1K_2)_\rho=\sum_{\rho_1+\rho_2=\rho}k_{1,\rho_1}k_{2,\rho_2}$.

**Lemma 5.4.** The quasi-local kernels of finite norm form a Banach algebra with unit. If $\lvert\!\lvert\!\lvert K\rvert\!\rvert\!\rvert_a\le\frac12$, then $(1+K)^{-1}$ and $\log(1+K)$ are given by their power series in this algebra.

*Proof.* If $d(x,z)\le\rho_1$, the ball $B_{\rho_2}(z)$ lies in $B_{\rho_1+\rho_2}(x)$, so the product is a quasi-local kernel. The Leibniz rule and the weights $1/k!$ give $\lvert fg\rvert_{(\delta)}\le\lvert f\rvert_{(\delta)}\lvert g\rvert_{(\delta)}$. The directions refer to no anchor. The rest is standard. $\square$

**Lifts.** Let $K_0$ be a flat kernel (the case $W=U=1$ on the infinite lattice, invariant under coarse translations), with $\lVert K_0\rVert_b$ the larger of its weighted row and column sums with weight $e^{b\,d(x,y)}$. Its lift $\mathcal V(K_0)$ multiplies each entry by the adjoint transport of $W$ from $y$ to $x$, averaged over the $24$ paths that run along the axes one after the other. On a torus $K_0$ is first periodized. Each lifted path has its own transport and its boundary sign. Entries between coarse sites are also transported with $W$.

**Lemma 5.5.** Let $a>0$ and $b>8a$. There is $C=C(a,b,R_0)$ with the following properties.
(a) $\lvert\!\lvert\!\lvert\mathcal V(K_0)\rvert\!\rvert\!\rvert_a\le C\lVert K_0\rVert_b$.
(b) $\lvert\!\lvert\!\lvert\mathcal V(K_1)\mathcal V(K_2)-\mathcal V(K_1K_2)\rvert\!\rvert\!\rvert_a\le C\delta\,\lVert K_1\rVert_b\lVert K_2\rVert_b$.
(c) If entries between coarse sites are transported with the coarse links $U$ instead, the lift changes by at most $C\delta\lVert K_0\rVert_b$ in the norm of (a).

*Proof.* Let $\ell$ be a length. A transport along a path of length $\ell$ has norm one and $k$ derivatives in unit directions of size at most $\ell^k$. So its norm $\lvert\cdot\rvert_{(\delta)}$ is at most $\sum_{k\le R_0}\ell^k/k!\le(1+\ell)^{R_0}$. An entry at distance $d$ has paths of length $\ell\le4d$ and is assigned to $\rho=4d+1$. The weight $e^{a(4d+1)}(1+4d)^{R_0}$ is at most $Ce^{bd}$. This gives (a). In (b) the paths $x\leftarrow z\leftarrow y$ and $x\leftarrow y$ form a closed path of length $\ell\le8(d_1+d_2)$ on the covering lattice. Sorting its steps by exchanges of neighbours shows that its transport $g$ satisfies $\lVert g-1\rVert\le\ell^2\delta$ in the fundamental representation, hence at most $2\ell^2\delta$ in the adjoint representation. The derivatives of order $k\ge1$ carry $\delta^k\ell^k/k!\le\delta\ell^k/k!$. So the difference has $\lvert\cdot\rvert_{(\delta)}\le C\delta(1+\ell)^{R_0+2}$ and is assigned to $\rho=\ell+1$. All plaquettes and links used lie in the ball. The weight $e^{a(\ell+1)}(1+\ell)^{R_0+2}$ is at most $Ce^{b(d_1+d_2)}$. Sum over $z$ and over $x$ or $y$. In (c) a path of $n$ coarse steps is changed in $n$ factors by $\delta$ each. $\square$

**Lemma 5.6 (functions of a lifted matrix).** Let $K_0$ be a Hermitian flat kernel with $\lVert K_0\rVert_{b_0}\le c_1$ for some $b_0>0$, and let $f$ be holomorphic near its spectrum. Let $K$ be a quasi-local kernel with $\lvert\!\lvert\!\lvert K-\mathcal V(K_0)\rvert\!\rvert\!\rvert_{a_0}\le c_2\varepsilon$, $\varepsilon\ge\delta$. There are $a,\varepsilon_*>0$ and $C$, depending only on $c_1,c_2,a_0,b_0,f$ and the distance of a contour around the spectrum from the spectrum, such that for $\varepsilon\le\varepsilon_*$ the contour integral $f(K)$ exists as a quasi-local kernel and $\lvert\!\lvert\!\lvert f(K)-\mathcal V(f(K_0))\rvert\!\rvert\!\rvert_a\le C\varepsilon$. Its value is the operator $f(K)$ in the usual sense.

*Proof.* For $\zeta$ on the contour $\lVert(\zeta-K_0)^{-1}\rVert\le c$. For small $b$ the matrix $e^{b\phi}K_0e^{-b\phi}$ with $\phi=d(\cdot,x_0)$ differs from $K_0$ by less than $1/(2c)$ in norm, by the weighted row and column sums. Hence $\lVert(\zeta-K_0)^{-1}(x,x_0)\rVert\le2c\,e^{-b\,d(x,x_0)}$ (Combes–Thomas), uniformly in $\zeta$. So $R_0(\zeta)=(\zeta-K_0)^{-1}$ has a finite norm $\lVert\cdot\rVert_{b/2}$. Let $a\le a_0$ and $8a<b/2$. By Lemma 5.5

```math
(\zeta-K)\,\mathcal V(R_0(\zeta))=1+O(\varepsilon),\qquad\mathcal V(R_0(\zeta))\,(\zeta-K)=1+O(\varepsilon)
```

in the norm $\lvert\!\lvert\!\lvert\cdot\rvert\!\rvert\!\rvert_a$, since $\mathcal V(1)=1$. By Lemma 5.4 $\zeta-K$ is invertible in the algebra for small $\varepsilon$, with inverse $\mathcal V(R_0(\zeta))+O(\varepsilon)$. Integrate against $f(\zeta)$. The value map is a homomorphism, so the value is the usual inverse. $\square$

### 5.3 The theorem

**Reference projections.** For $s<N$ let $P_s(U)=\frac12(1+\operatorname{sgn}\mathcal V_U(2P_s-1))$, where $\mathcal V_U$ is the lift on the lattice of level $s$ with its own links. For $s=N$ let $P_N(U)=\frac12(1+\operatorname{sgn}H(U))$. By (F2) and Lemma 5.6, used on one lattice with constants that depend on $j$ only, there is $\eta_j>0$ such that $P_s(U)$ is defined, quaternionic, gauge covariant, smooth and quasi-local if all plaquettes satisfy $\lVert1-U_p\rVert\le\eta_j$. (The matrix $H(U)$ is the lift of the free $H$, since it couples nearest neighbours only.)

**Theorem 5.7 (one step).** Fix $j$, $L$, $R_0$ and the exponent $\mathsf P$. There are $\delta_L,g_L,a_L>0$ and $C_L$, independent of the level and the period, such that the following holds if everything is $\delta$-good with $\delta\le\delta_L$ and $G=(1-P)GP$ is quaternionic with $\lvert\!\lvert\!\lvert G\rvert\!\rvert\!\rvert_{a}\le g\le g_L$, where $P=P_{s+1}(W)$, $P'=P_s(U)$. ($a_L$ may depend on the rate $a$.)

(i) $\operatorname{rank}P-\dim\mathfrak h_+=\operatorname{rank}P'-\dim\mathfrak h'_+$, the matrix $\mathsf A$ is invertible, and $\Lambda>0$. Hence $\mathcal C_S\bigwedge(1+G)\Psi_P=\Lambda\bigwedge(1+\mathsf Y)\Psi_{P'}$.
(ii) $\mathsf Y$, $M$, $E_h$, $E_p$ are quasi-local. With the free data on the right side,

```math
\lvert\!\lvert\!\lvert\mathsf Y\rvert\!\rvert\!\rvert_{a_L}+\lvert\!\lvert\!\lvert M-\mathcal V(M_0)\rvert\!\rvert\!\rvert_{a_L}+\lvert\!\lvert\!\lvert E_{h,p}-\mathcal V(E_{h,p;0})\rvert\!\rvert\!\rvert_{a_L}\le C_L(\delta+g). \tag{5.2}
```

(iii) $\log\Lambda-\log\Lambda_{\rm free}=\sum_x\sum_\rho\phi_{x,\rho}$, a sum over the sites of $\mathfrak K$. $\phi_{x,\rho}$ is real, invariant under gauge transformations, reads only links in $B_\rho(x)$, and $\sum_\rho e^{a_L\rho}\lvert\phi_{x,\rho}\rvert_{(\delta)}\le C_L(\delta+g)$ on the infinite lattice. On a torus the bound is $C_L(\delta+g+e^{-c_Ln_s})$. $\Lambda_{\rm free}$ is the free value, per site and then summed.
(iv) If $C_L(\delta+g)\le L^{-20-j}$, which holds after decreasing $\delta_L,g_L$, then with $l$ the distance in coarse units

```math
\sup_x\sum_y(1+l)^{\mathsf P}\lVert E(x,y)\rVert\le C_jL^{-3/2},\qquad\sup_y\sum_x(1+l)^{\mathsf P}\lVert E(x,y)\rVert\le C_jL^{5/2},\qquad\sup_x\sum_{x'}(\lVert M\rVert+\lVert1-M\rVert)(x,x')\le C_L . \tag{5.3}
```

(v) Up to order $R_0$, derivatives in directions with $\lvert\xi_e\rvert\le(1+d(x,e))^{\mathsf P}$, $x$ the row index, of all these quantities are bounded in the norms of (ii), (iii) by $C_L$ (with a smaller $a_L$).
(vi) All statements remain true for the wave factor $e^{\zeta/2}$ of Corollary 4.3, $\lvert\zeta\rvert\le\delta$, with $\log\Lambda$ holomorphic in $\zeta$.

*Proof.* Let $\varepsilon=\delta+g$. Write $O(\varepsilon)$ for quasi-local kernels of norm at most $C_L\varepsilon$ at some rate that depends on $L$ only and may decrease finitely many times.

*Step 1.* $P=\mathcal V(P_{s+1})+O(\delta)$. This is Lemma 5.6 with the sign function, applied to $\mathcal V(2P_{s+1}-1)$ or to $H(W)$. The coarse plaquettes are at most $C_L\delta$, since each coarse link is close to a product of fine ones. So $P'=\mathcal V(P_s)+O(\delta)$, by Lemma 5.6 on the coarse lattice and Lemma 5.5(c). The matrices $A_F$, $A_G$ are lifts of their free values up to $O(\delta)$: $S$ is a finite average of transports along paths in a cell of radius $C_jL$.

*Step 2.* Extend $\mathsf A$ to $\mathcal A=(A_FBP,\ A_G(1-P')):\mathfrak h\oplus\mathfrak h'\to\mathfrak K$ and put $Z=\mathcal A\mathcal A^\dagger$. By Lemma 5.5 $Z=\mathcal V(Z_0)+O(\varepsilon)$. By Lemma 5.1 the spectrum of the free $Z_0$ lies in $[c_jL^{-2},2]$. (Lemma 2.2 gives $\lVert A_F\rVert,\lVert A_G\rVert\le1$.) The kernel of $Z_0$ decays exponentially by (F2). So by Lemma 5.6 $Z$ is invertible, $Z^{-1}=\mathcal V(Z_0^{-1})+O(\varepsilon)$ and $\log Z=\mathcal V(\log Z_0)+O(\varepsilon)$. In the same way let $\mathcal R=P\oplus(1-P')$ and $Z^\flat=\mathcal A^\dagger\mathcal A+1-\mathcal R$ on $\mathfrak h\oplus\mathfrak h'$. In the free case it is $\ge c_jL^{-2}$ by Lemma 5.1. So $Z^\flat$ is invertible for small $\varepsilon$.

*Step 3.* $\mathcal A$ vanishes on $\ker\mathcal R$ and restricts to $\mathsf A$ on $\operatorname{ran}\mathcal R$. $Z$ invertible means that $\mathsf A$ is surjective, $Z^\flat$ invertible that it is injective. So the dimensions agree, which is the statement on the ranks. $\mathsf A$ is quaternionic and invertible, so $\Lambda>0$ by Lemma 1.1(c). The rest of (i) is Theorem 4.2.

*Step 4.* $\mathsf A^{-1}=\mathsf A^\dagger(\mathsf A\mathsf A^\dagger)^{-1}$, that is $K=PB^\dagger A_F^\dagger Z^{-1}$ and $T=(1-P')A_G^\dagger Z^{-1}$. The quantities (4.4) are finite products of quasi-local kernels which are lifts up to $O(\varepsilon)$. By Lemma 5.5(b) so are the products, and the lifted free value of $\mathsf Y$ is zero. This proves (ii). (iii) $\log\Lambda=\frac12\operatorname{Tr}\log Z$. Let $\phi_{x,\rho}$ be half the trace over spin and colour of the entry $(x,x)$ of the component $\rho$ of $\log Z-\mathcal V(\log Z_0)$. On the infinite lattice the diagonal entry of a lift is the free value, because all paths from $x$ to $x$ are empty. On a torus the periodized kernel has further entries $(x,x)$ that belong to closed paths which wind around the torus. Their length is at least $Ln_s$, they occur in the free value with trivial transports, and the difference is at most $C_Le^{-c_Ln_s}$ per site. We include it in $\phi_{x,\rho}$ with $\rho\ge n_s$. In (ii) no such correction occurs, since there the comparison is with the lift, which contains the same winding paths.

*Step 5.* (iv): the transports in a lift have norm one, so the lift of the free end satisfies the bounds of (5.1), and $e^{\kappa_jl/2}\geq c(1+l)^{\mathsf P}$. For the correction $e^{a_L\rho}\ge c_L(1+\rho)^{\mathsf P}$ and (5.2) give at most $C_L\varepsilon$, which is smaller. (v): $k_\rho(x,\cdot)$ reads only links within distance $\rho$ of $x$. So a direction of the stated kind is at most $(1+\rho)^{\mathsf P}$ times a unit direction, $k$ derivatives cost $k!\,\delta_L^{-k}(1+\rho)^{\mathsf Pk}$ in the norm of Definition 5.3 with $\delta=\delta_L$, and the polynomial is absorbed by $e^{a_L\rho}$. (vi): let $\mathcal A_\zeta$ be formed with the wave factor and put $Z_\zeta=\mathcal A_\zeta\mathcal A^\dagger=Z+O(\zeta)$. For small $\zeta$ it is invertible, $\mathsf A_\zeta^{-1}=\mathsf A^\dagger Z_\zeta^{-1}$, and $\Lambda_\zeta/\Lambda_{\zeta=0}=\det(Z_\zeta Z^{-1})$. The logarithm is again given by the power series. $\square$

**Remark (rate).** In (5.3) the ends carry polynomial weights $(1+l)^{\mathsf P}$, or an exponential weight with a rate that depends on $L$. The free ends have the weight $e^{\kappa_jl/2}$ with $\kappa_j$ independent of $L$. We do not prove this for the ends in a curved field. The notes use only the moments.

**What replaces the powers of $L$ in the notes.** `overlap_occupied_curvature_dec24.md` and `overlap_schedule_bands_dec26.md`, §4 follow explicit powers such as $\delta\le cL^{-200}$. Theorem 5.7 needs no such count, because $\delta_L$ is chosen after $L$ and only the leading terms in (5.3) must have constants $C_j$.

## 6. Slots, norms and sums

This section states the norms that the notes quote as (119.4)–(119.5), the packing (118.9)–(118.10), and the sums they use with them.

### 6.1 Slots and their evaluation

Let $\mathfrak A$ be the exterior algebra generated by creating slots $c^+_x$ and removing slots $c^-_x$, one of each for every unit vector $e_x$ of $\mathfrak h$ (site, spin, colour). For a projection $P$ let $\mathrm{ev}_P(c_x^+)=a^\dagger((1-P)e_x)$, $\mathrm{ev}_P(c_x^-)=a(Pe_x)$.

**Lemma 6.1.** (a) $\mathrm{ev}_P$ extends to a homomorphism of algebras from $\mathfrak A$ to the operators on $\mathfrak F$.
(b) If $\mathsf Y=(1-P)\mathsf YP$, then $\bigwedge(1+\mathsf Y)\Psi_P=\mathrm{ev}_P\bigl[\exp\sum_{x,x'}\mathsf Y(x,x')c_x^+c_{x'}^-\bigr]\Psi_P$.
(c) In the situation of Theorem 4.2(b), for $\psi\in\mathfrak A$,

```math
\mathcal C_S\,\mathrm{ev}_P[\psi]\,\textstyle\bigwedge(1+G)\Psi_P=\Lambda\;\mathrm{ev}_{P'}[\mathsf T\psi]\,\bigwedge(1+\mathsf Y)\Psi_{P'},
```

where $\mathsf T$ is the linear map that sends a product of slots to the sum over all partial pairings of the ordered product with the replacements

```math
c^+_x\mapsto\sum_y\bigl(E_p^\dagger(1-P)\bigr)_{yx}c^+_y,\qquad c^-_x\mapsto\sum_y\overline{(E_h^\dagger P)_{yx}}\,c^-_y,\qquad c_x^+c_{x'}^-\mapsto\mathsf Q(x,x')=(PM(1-P))_{x'x},\quad c_{x'}^-c_x^+\mapsto-\mathsf Q(x,x').
```

*Proof.* (a) All evaluated slots anticommute, since $\langle(1-P)e_x,Pe_{x'}\rangle=0$. (b) The exponent acts as the second quantization of $\mathsf Y$ on $\operatorname{ran}P$. $\mathsf Y^2=0$, so $\bigwedge e^{\mathsf Y}=\bigwedge(1+\mathsf Y)$. (c) is Theorem 4.2(c). $E_p^\dagger x\in\ker P'$ and $E_h^\dagger y\in\operatorname{ran}P'$, so the ends are evaluated slots of $P'$. The two contractions are $\langle Pe_{x'},M(1-P)e_x\rangle$ and $\langle Pe_{x'},(1-M)(1-P)e_x\rangle$, and they add up to zero. $\square$

A product with two equal slots is zero in $\mathfrak A$. So all products that occur have *distinct* slots, also when several terms of the interaction are multiplied. This is the reason why no factorial appears below.

### 6.2 Norms

For a finite set $X$ of sites let the *cover number* $n_r(X)$ be the least number of balls of radius $r$ whose union contains $X$ and which are connected by overlaps. Then

```math
\lvert X\rvert\le(2r+1)^4n_r(X),\quad d(x,x')\le(2r+1)\,n_r(X)\ (x,x'\in X),\quad n_r(X\cup X')\le n_r(X)+n_r(X')\ \text{if }X\cap X'\neq\emptyset. \tag{6.1}
```

**Definition 6.2.** Fix a level with $b=b_s$, field size $t=t_s$, slot weight $h$, a power $\mathsf P$ and an order $\mathsf R$. (The notes use $\mathsf P=2,\mathsf R=6$ for the first four index values and $\mathsf P=J_s-2$, $\mathsf R=J_s+1$ on the schedule.) A *regular array* $E$ is a family of coefficients $E_{X,I}$, where $X$ is a support with an anchor $o\in X$ and $I$ a list of distinct slots at sites of $X$. The coefficient reads the links in $X$ and carries the indicator that $X$ contains no flagged site. For such a coefficient $\lvert f\rvert_o$ is the supremum of $\lvert\partial_{\xi_1}\cdots\partial_{\xi_k}f\rvert$, $k\le\mathsf R$, over fields without flags in $X$ and over directions with $\lvert\xi_e\rvert\le t(1+d(o,e))^{\mathsf P}$. The *anchored* and the *hit* norm are

```math
\lVert E\rVert_A=\sup_o\sum_{X\text{ with anchor }o}e^{An_b(X)}\sum_Ih^{\lvert I\rvert}(1+d_o(I))^{\mathsf P}\lvert E_{X,I}\rvert_o,\qquad
\lVert E\rVert^{\rm hit}_A=\sup_x\sum_{X\ni x}(\text{same summand}),
```

with $d_o(I)$ the largest distance of a slot from $o$. An *exceptional array* $K$ is a family $K_{X,\mathcal F,I}$ with $\emptyset\neq\mathcal F\subset X$, multiplied by the indicator that the set of flagged sites in $X$ is $\mathcal F$. Its norm is the hit norm with $\sup\lvert K_{X,\mathcal F,I}\rvert$ and the sum over $\mathcal F$ included, without derivatives and without distance weight.

**Lemma 6.3.** (a) $\lVert E\rVert^{\rm hit}_{A-1}\le C(1+b)^4\lVert E\rVert_A$. (b) Let $o$ be the anchor of $X$, $o'$ the parent of $o$ in the coarse lattice, and let the slots $i\in I$ move to coarse sites at coarse distance $l_i$ from $i/L$. Then the output list $I'$ satisfies $1+d_{o'}(I')\le3(1+d_o(I))\prod_i(1+l_i)$.
(c) Let $b_{s+1}\le2b_s$. If $X$ on level $s+1$ has cover number $n$ for the radius $b_{s+1}$, then the set of parents of $X$ has cover number at most $C(1+n/L)$ for the radius $b_s$. If $d$ paths of total coarse length $l$ that start in $X$ are added, the cover number is at most $C(1+n/L)+Cd+Cl/b_s$. $C$ does not depend on $L$.

*Proof.* (a) If $x,o\in X$, then $1\le e^{n_b(X)}e^{-d(x,o)/(2b+1)}$ by (6.1). Sum over $o$. (b) A slot at $i$ arrives within $d_o(i)/L+l_i+1$ of $o'$. (c) Order the $n$ balls along a walk through a spanning tree of their overlap graph, with at most $2n$ steps. Consecutive centres are at fine distance at most $2b_{s+1}+1$. A stretch of $\lceil L/8\rceil$ steps has fine length at most $(L/8+1)(2b_{s+1}+1)$, which corresponds to a coarse length at most $Cb_s$. Cover each stretch by a bounded number of balls. A path of length $l_i$ is covered by $C(1+l_i/b_s)$ balls. $\square$

**Lemma 6.4 (cost of a product of slots).** Let $\mathsf E(i,y)$ and $\mathsf Q(i,i')$ satisfy $\sup_i\sum_y(1+l)^{\mathsf P}\lvert\mathsf E(i,y)\rvert\le\mathsf s$ and $\sup_i\sum_{i'}\lvert\mathsf Q(i,i')\rvert\leq\varkappa$, in both orders of the arguments. For a list $I$ of $d$ distinct slots,

```math
\sum_{\text{partial pairings}}\ \prod_{\text{pairs}}\lvert\mathsf Q\rvert\prod_{i\ \rm open}\sum_{y_i}(1+l_i)^{\mathsf P}\lvert\mathsf E(i,y_i)\rvert\;h^{\#\rm open}\le h^d\,\bigl(\mathsf s+2\sqrt\varkappa/h\bigr)^d .
```

The bound remains true if the sum over pairings is restricted, and for a product of several lists (whose union has distinct slots) with $d$ the total number.

*Proof.* Divide by $h^d$. Each pair carries $h^{-2}$ and each open slot $1$. Order the slots, call the smaller slot of a pair the sender and the larger one the acceptor. Give each acceptor the factor $u=\sqrt\varkappa/h$ and each sender the factor $u^{-1}$. Drop the requirement that senders and acceptors match. Since the slots of the list are distinct, the sum over the partner of a sender is at most $\varkappa$. Every slot is open, a sender or an acceptor, and the three possibilities cost at most $\mathsf s$, $\varkappa h^{-2}u^{-1}=u$ and $u$. $\square$

By (5.3) $\mathsf s=C_jL^{-3/2}$ and $\varkappa=C_L$. If $h$ is chosen after $L$, the bracket is at most $2C_jL^{-3/2}$.

**Lemma 6.5 (packing).** Let $\mathrm{Bad}$ be a finite set of flagged sites, and for an exceptional array $K$ let

```math
\mathcal P(K)=\sum_{\{(X_i,\mathcal F_i)\}}\prod_iK_{X_i,\mathcal F_i},\qquad X_i\text{ pairwise disjoint},\quad\mathcal F_i=X_i\cap\mathrm{Bad},\quad\bigcup_i\mathcal F_i=\mathrm{Bad}. \tag{6.2}
```

Then $\mathcal P(K)=1$ if $\mathrm{Bad}=\emptyset$, and the sum of the absolute values of the terms is at most $\prod_{x\in\mathrm{Bad}}(1+\lVert K\rVert_0^{\rm hit})$. $\mathcal P(K)$ is a polynomial in the entries of $K$ in every finite volume.

*Proof.* Without flags only the empty family qualifies. Order the flagged sites and attach each member of the family to its least flag. A site $x\in\mathrm{Bad}$ is the least flag of at most one member, which contains $x$. So the sum is at most the product over $x$ of one plus the sum over all members that contain $x$. $\square$

### 6.3 Gases of clusters, with insertions

Let $\mathfrak B$ be a commutative Banach algebra (here: even elements of $\mathfrak A$ with the weights $h$, with coefficients that are functions of the coarse links). A *gas* is a family of *activities* $\rho(\Gamma)\in\mathfrak B$, $\Gamma$ in a finite index set, with nonempty supports $X_\Gamma$, and $\mathcal Z=\sum\prod_i\rho(\Gamma_i)$, the sum over all families with pairwise disjoint supports (the empty family gives $1$).

**Theorem 6.6.** Fix $r\ge1$, $A\ge0$ and let $v=(2r+1)^4$,

```math
B=\sup_x\sum_{\Gamma:\,x\in X_\Gamma}\lvert\rho(\Gamma)\rvert\,e^{(A+1)n_r(X_\Gamma)},\qquad4vB\le\tfrac12 .
```

Then $\mathcal Z=\exp\Sigma$ with $\Sigma=\sum_{k\ge0}\frac1{(k+1)!}\sum_{\Gamma_0,\dots,\Gamma_k}\varphi(\mathcal G)\prod_i\rho(\Gamma_i)$, where $\mathcal G$ is the graph of intersections of the supports, assumed connected, and $\varphi(\mathcal G)$ is the sum of $(-1)^{\#\rm edges}$ over its connected spanning subgraphs. The terms with $k\ge k_0$ and with a given site in $X=\bigcup X_{\Gamma_i}$ satisfy

```math
\sum\frac{\lvert\varphi\rvert}{(k+1)!}\prod_i\lvert\rho(\Gamma_i)\rvert\,e^{An_r(X)}\le2B\,(4vB)^{k_0}. \tag{6.3}
```

*Proof.* Expand $\prod_{i<i'}(1-1_{X_i\cap X_{i'}\neq\emptyset})$ into graphs. The exponential formula gives $\Sigma$, as an identity of power series in the activities, and by (6.3) it converges. $\lvert\varphi(\mathcal G)\rvert$ is at most the number of spanning trees of $\mathcal G$ (O. Penrose, in *Statistical Mechanics: Foundations and Applications*, ed. T. Bak, Benjamin 1967; proof: assign to a connected subgraph the tree in which each vertex is joined to its neighbour of least label in the preceding layer; the subgraphs with a given tree $T$ form an interval $T\subset\mathcal C\subset T\cup\mathcal M(T)$, and the alternating sum over the interval is $\pm1$ or $0$). Fix a tree and choose as its root a cluster that contains the given site. By (6.1) $n_r(X)\le\sum n_r(X_{\Gamma_i})$. Sum from the leaves. A child intersects its parent $\Gamma$ in one of at most $vn_r(X_\Gamma)$ sites. A vertex with $q$ children costs $(vn)^q\le v^qq!\,e^n$, which the spare unit in $A+1$ pays. A tree contributes at most $B^{k+1}v^k\prod_iq_i!$. $\sum_T\prod_iq_i!$ over the trees on labels $0,\dots,k$ with a given root is $k!$ times the number of plane rooted trees with $k$ edges, at most $k!\,4^k$. There are at most $k+1$ choices of the root, and $(k+1)\,k!=(k+1)!$. So the sum over $k\geq k_0$ is at most $B\sum_{k\ge k_0}(4vB)^k$. $\square$

**Proposition 6.7 (insertions in a gas).** Let $F_1,\dots,F_\mathsf n$ be insertions with supports $X^1,\dots,X^{\mathsf n}$. Suppose that the integral with an additional factor $\prod_i(1+\zeta_iF_i)$ is a gas for each $\zeta$, with activities that are affine in each $\zeta_i$, such that a cluster with a factor $\zeta_i$ has support containing $X^i$. Assume that for $\lvert\zeta_i\rvert\le\mathsf r_i$ the bound $4vB\le\frac12$ holds, with the absolute values of all coefficients of $\zeta$. For $q\subset\{1,\dots,\mathsf n\}$, $q\ne\emptyset$, let $\mathsf T_q=\bigl(\prod_{i\in q}\partial_{\zeta_i}\bigr)\log\mathcal Z\big|_{\zeta=0}$. Then

(a) the integral with the insertions $\prod_{i}F_i$, divided by the integral without insertions, is $\sum_\pi\prod_{q\in\pi}\mathsf T_q$, the sum over the partitions $\pi$ of $\{1,\dots,\mathsf n\}$;
(b) $\mathsf T_q$ is a sum over connected families of clusters whose union $X$ contains all $X^i$, $i\in q$. Clusters that are not connected to an insertion do not occur;
(c) the sum of the absolute values of the terms of $\mathsf T_q$, with weight $e^{An_r(X)}$, is at most $\prod_{i\in q}\mathsf r_i^{-1}$. In particular, with $D$ the largest distance between two of the sets $X^i$, $i\in q$,

```math
\lvert\mathsf T_q\rvert\le e^{-AD/(2r+1)}\prod_{i\in q}\mathsf r_i^{-1}. \tag{6.4}
```

*Proof.* The integral with all insertions is $\prod_i\partial_{\zeta_i}\mathcal Z$ at $\zeta=0$. Differentiate $\mathcal Z=e^{\log\mathcal Z}$. (b) A term of $\Sigma$ contributes to $\mathsf T_q$ only if each $i\in q$ occurs in one of its clusters. (c) Let $\mathsf M(\zeta)$ be the series of the absolute values of the terms of $\Sigma$ that contain a fixed site of $X^i$, $i\in q$, with the weight $e^{An_r(X)}$. It has nonnegative coefficients and is at most $2B\le1$ at $\zeta_i=\mathsf r_i$ by (6.3). So its coefficient of $\prod_{i\in q}\zeta_i$ is at most $\prod\mathsf r_i^{-1}$. The last claim is (6.1). $\square$

This is the forward counterpart of Theorem 3.5. A local insertion at the fine level becomes after the integration a sum of local terms around its parent cells, with exponentially decaying size. Products of insertions at distances larger than a few multiples of $r$ factorize up to (6.4), and the vacuum clusters cancel. Exact finite range holds for the direction (3.3) only. The hypothesis on the gas (that the integral with the insertion has cluster form with the stated bound) is what the step theorem of the article and `overlap_schedule_products_dec26.md` supply.

## 7. The stationary rows

This section proves what the notes quote as Lemma 119.1 with (119.2) and (119.7)–(119.10). We work on the infinite lattice first. This makes the statements on finite tori sharper than in `overlap_occupied_stationary_dec24.md`: no winding labels are needed, and the numbers $u_{f,s}$ do not depend on the torus at all.

### 7.1 Setting

**Rows.** For $x$ in the lattice of level $s$ and a plaquette $p$ let $f_p^x(U)\in\mathfrak{su}(2)$ be the Lie algebra component of $U_p$ (a fixed smooth odd function that equals $\log U_p$ up to third order), averaged over the four corners at which $U_p$ may be based and transported to $x$ along coordinate paths, averaged over the $24$ orders of the axes. With $U=e^B$ its linear part is $(dB)_p$. A *row of degree $k$* is a kernel

```math
G(x,y;U)=\sum_{p_1,\dots,p_k}c(x,y;p_1,\dots,p_k)\bigl[f^x_{p_1}(U)\otimes\cdots\otimes f^x_{p_k}(U)\bigr]\,\tau_{xy}(U), \tag{7.1}
```

where $\tau_{xy}$ is the averaged adjoint transport and $c$ maps the colour tensor to colour matrices, equivariantly under global colour rotations, times a spin matrix. We say that (7.1) is based at $x$. A row may also contain terms based at $y$, with $f^y_{p_i}$ in place of $f^x_{p_i}$ and the transport on the left. With $r=d(x,y)+\sum_id(x,p_i)$ for terms based at $x$, and $r=d(x,y)+\sum_id(y,p_i)$ for terms based at $y$, let

```math
\lVert G\rVert_a=\max\Bigl\{\sup_x\sum_y,\ \sup_y\sum_x\Bigr\}\sum_{p_1,\dots,p_k}(1+r)\,e^{ar}\,\lvert c(x,y;p_1,\dots,p_k)\rvert , \tag{7.2}
```

summed over both kinds of terms.
A *scalar of degree two* is $I(U)=\sum_oI_o(U)$, $I_o=\sum_{p,p'}c_o(p,p')\langle f_p^o,f_{p'}^o\rangle$ with real $c_o$, $r=d(o,p)+d(o,p')$ and $\lVert I\rVert_a=\sup_o\sum(1+r)e^{ar}\lvert c_o(p,p')\rvert$. All rows are invariant under lattice translations. They are also covariant under signed permutations of the axes, where reflections act by $G\mapsto-RG^\dagger R^\dagger$ (Lemma 4.4), and quaternionic. Such a reflection exchanges the two kinds of terms and preserves the norm.

**The fine field.** Let $\mathcal S(a,B)$ be the classical functional of the step: the action $S_{\mathrm{cl},s+1}(e^a)$ plus the block penalty, for the fine field $e^a$ and the coarse field $e^B$. On each cell fix a tree of links from the centre to all sites. In the tree gauge ($a=0$ on the trees) let $V(B)=\exp(a_1(B)+a_2(B)+\cdots)$ be the stationary point as a formal power series in $B$. We use:

* **(G1)** The quadratic part of $a\mapsto\mathcal S(a,0)$ in the tree gauge is $\frac12\langle a,\mathsf Fa\rangle$ with $\mathsf F\ge c_L$ and an exponentially decaying kernel. *Reference:* `proofs/gauge/predictor.md`, Lemma B1, gives $\lVert a\rVert^2\le C_L(\lVert da\rVert^2+\lVert Qa\rVert^2)$ in the tree gauge. The metric is $\geq c_j$ with exponential decay by `proofs/gauge/linear-flow.md`, Theorem 1(b),(c).
* **(G2)** The cubic part of $\mathcal S$ at zero has a kernel, symmetric in its three link arguments (fine or coarse), with exponentially weighted sums $\le C_L$ when one argument is fixed. *Status:* for $s+1=N$ this holds, because the plaquette action and the penalty have finite range and are analytic near the flat field (`proofs/gauge/predictor.md`, Theorem A and Lemma A4). For $s+1<N$ it is a hypothesis, see §13, item 1.
* **(G3)** $d\,a_1(B)=\Psi\,dB$ with $\sup_p\sum_{p'}e^{\kappa_jd(p/L,p')/2}\lvert\nabla^i\Psi(p,p')\rvert\le C_jL^{-2-i}$ for $i=0,1$. The quadratic part of $S_{\mathrm{cl},s}$ is $\frac12\langle dB,\mathsf H\,dB\rangle$, where $\mathsf H$ has an exponentially decaying kernel with constants $C_j$, is diagonal in the orientation, and $\mathsf H(p{=}0)=1$. *Reference:* `proofs/gauge/linear-flow.md`, Theorems 1 and 2(c).

**The matching conditions.** Let $P_s=P_s(U)$ and

```math
v_s(U)=e^{-I_s(U)}\textstyle\bigwedge\bigl(1+(1-P_s)\,G_s\,P_s\bigr)\Psi_{P_s},\qquad G_s=G_s^{(1)}+G_s^{(2)},\qquad G_N=I_N=0 . \tag{7.3}
```

Apply the step to $v_{s+1}(V(B))$ at the coarse field $U=e^B$. Theorem 5.7 gives a graph $\mathsf Y(B)$ and $\log\Lambda(B)$. We require

```math
\bigl[\mathsf Y(B)-(1-P_s)G_sP_s\bigr]_{\le2}=0,\qquad
\bigl[I_{s+1}(V(B))-\log\Lambda(B)+\log\Lambda(0)-I_s(U)\bigr]_{\le2}=u_{f,s}\,\tfrac12\langle dB,\mathsf H\,dB\rangle , \tag{7.4}
```

where $[\,\cdot\,]_{\le2}$ is the Taylor polynomial of degree two in $B$, for $B$ of finite support. The second equation is an identity of sums over sites of local terms; $\log\Lambda$ is the sum of its local terms by Theorem 5.7(iii).

**Theorem 7.1.** Assume (F1)–(F3), (G1)–(G3). For each index $j$ one can choose a ratio $L(j)$, and then a length of the intervals of levels with constant index $j$, such that for every $N$ the following holds, with bounds $C_j'$ and rates $c_j'>0$ that do not depend on $s$, $N$.

(i) There are rows $G_s$, scalars $I_s$ and numbers $u_{f,s}$, $0\le s<N$, that satisfy (7.4) on the infinite lattice, with $\lVert G_s^{(k)}\rVert_{c'_j}\le C'_j$, $\lVert I_s\rVert_{c_j'}\le C_j'$, $\lvert u_{f,s}\rvert\le C_j'$, $j=J_s$ (for $u_{f,s}$ and the step: $j=J_{s+1}$).
(ii) On a torus with periodic links and any choice of boundary signs of the gluino, evaluate the same rows on the periodic extension of the field, with the signs on the transports. Then the first equation of (7.4) holds exactly, and the second holds with an additional term that is a sum over sites $o$ of quadratic forms $\sum_{e,e'}\mathsf w_o(e,e')B_eB_{e'}$ with $\sup_o\sum_{e,e'}\lvert\mathsf w_o(e,e')\rvert\le C'_je^{-c'_jn_s}$.
(iii) The numbers $u_{f,s}$ and the rows depend on the sequence of steps between $s$ and $N$ only, not on the torus.

### 7.2 Proof

**Step 1: independence of the tree, covariance.** Let $g$ be a fine gauge transformation with $g=1$ at the block centres. $S$, $P_{s+1}$ and the rows are covariant, and $S$ is gauge covariant at the block centres with respect to its coarse index. So the output state $\mathcal C_{S}v_{s+1}$ is the same for $V$ and $V^g$. Hence $\mathsf Y$ and $\log\Lambda$ do not depend on the choice of the trees. With other values of $g$ at the centres one gets $\mathsf Y(U^{g})=g\,\mathsf Y(U)g^{-1}$ and the invariance of each local term of $\log\Lambda$. The stationary point is unique in the tree gauge as a formal power series by (G1), and the functional is invariant under translations by coarse sites, signed permutations and gauge transformations. So $\mathsf Y$ and the local terms of $\log\Lambda$ are covariant under these operations, for reflections by Lemma 4.4. The averages over axis orders in $S$ and in the lifts are invariant.

**Step 2: two Taylor orders with exponential decay.** $a_1$ in the tree gauge arises from the map $\mathsf A_0$ of `linear-flow.md` by a gradient that is a finite sum along the trees, so its kernel has exponentially weighted sums $\le C_L$. The second order of the stationary equation is $a_2=-\mathsf F^{-1}\mathsf c_3$, where $\mathsf c_3$ is the cubic force at $(a_1(B),B)$. By (G1) and the Combes–Thomas argument in the proof of Lemma 5.6, $\mathsf F^{-1}$ decays exponentially, and by (G2) so does the bilinear kernel of $a_2$. Now insert $W=V(B)$ in Theorem 5.7. Its derivatives in the links up to order two at $W=U=1$ and its dependence on $G$ are quasi-local with constants $C_L$. Hence the Taylor coefficients of degree $k\le2$ of $\mathsf Y$ and of the local terms of $\log\Lambda$ have the form

```math
H_k(u,v;e_1,\dots,e_k),\qquad\sup\sum e^{c(d(u,v)+\sum_id(u,e_i))}\lvert H_k\rvert\le C_L\,\mathsf q, \tag{7.5}
```

with coarse links $e_i$, some $c=c(L)>0$ that depends also on the rates of the incoming rows, and a polynomial $\mathsf q$ in the norms of the incoming rows. (Fix $u$ or $v$ in the supremum. For the scalar there is one site $u=o$.)

**Step 3: from potentials to curvatures.**

**Lemma 7.2.** Let $H$ be a $k$-linear form as in (7.5) such that $H(\dots,d\phi,\dots)=0$ in every argument for all $\phi$ of finite support. Then $H(B,\dots,B)=\sum c(u,v;p_1,\dots,p_k)(dB)_{p_1}\cdots(dB)_{p_k}$ with $\sup\sum(1+r)e^{c'r}\lvert c\rvert\le C(c,c')\,\sup\sum e^{c(\cdots)}\lvert H\rvert$ for $c'<c$.

*Proof.* Fix $u$. For $B$ given let $\phi(x)$ be the sum of $B$ along the coordinate path from $u$ to $x$. (Cut off $\phi$ far away; the exponential decay makes the error vanish in the limit.) $B-d\phi$ on the link $e=(x,x+\hat\mu)$ is the sum of $B$ along the closed path from $u$ to $x$ along the coordinate path, across $e$ and back. This loop has length at most $8d(u,e)+9$. By sorting it is the sum of at most $C(1+d(u,e))^2$ plaquettes at distance at most $d(u,e)+1$ from $u$. Replace every argument $B$ by $B-d\phi$ and insert these sums. Then $r\le d(u,v)+\sum_i(d(u,e_i)+1)$, and the polynomial factors are paid by $c-c'$. $\square$

**Step 4: the rows of degree one and two.** By Step 1 and since a gauge transformation $e^{t\phi}$ changes $e^{tB}$ into $\exp(t(B-d\phi)+O(t^2))$, the lowest nonvanishing Taylor coefficient of a covariant kernel is invariant under $B\mapsto B-d\phi$. By polarization it vanishes if one argument is a gradient. $\mathsf Y$ vanishes at $B=0$ by Lemma 5.1. So Lemma 7.2 applies to its degree-one part $H_1$. We obtain coefficients $c(u,v;p)$, average them over the signed permutations and over the quaternionic structure, which does not change $H_1$ by Step 1, and define $G_s^{(1)}$ by (7.1). Both $\mathsf Y$ and $(1-P_s)G^{(1)}_sP_s$ map $\operatorname{ran}P_s$ to $\ker P_s$, and their linear parts agree, since $H_1=(1-P_s(0))H_1P_s(0)$ with the free projections. The difference $\mathsf Y-(1-P_s)G^{(1)}_sP_s$ is covariant and vanishes to first order. Its degree-two part is treated in the same way and defines $G_s^{(2)}$. This solves the first equation of (7.4).

*Inherited part.* The incoming row $G^{(k)}_{s+1}$ of the same degree $k$ enters the degree-$k$ part linearly and at the free point only. By Theorem 4.2(d) its contribution is

```math
E_p^\dagger\,\bigl[G^{(k)}_{s+1}\bigr]_k(a_1(B))\,E_h ,\qquad\text{with }(da_1)_p=\sum_{p'}\Psi(p,p')(dB)_{p'} , \tag{7.6}
```

and the free ends of Lemma 5.2. (The factors $1-P$, $P$ are contained in the ends.) It is already written in curvatures. If the fine term has the end points $x,x'$ and plaquettes $p_i$, and the coarse term $u,v,p_i'$, then

```math
r_{\rm out}\le\frac{r_{\rm in}}L+(k+1)\,d(u,x/L)+d(x'/L,v)+\sum_id(p_i/L,p_i')+C .
```

Let $a'\le\min\{La,\kappa_j/16\}$. Then $(1+r_{\rm out})e^{a'r_{\rm out}}\le C_j(1+r_{\rm in})e^{ar_{\rm in}}$ times half of the exponential weights in (5.1) and (G3). For fixed $u$ sum over $v$, $p'_i$ (factors $C_jL^{-3/2}$ and $C_jL^{-2}$ each), over $x',p_i$ (the incoming norm) and over $x$ (factor $C_jL^{5/2}$). For fixed $v$ exchange the roles of the two ends. Terms based at $x'$ give terms based at $v$ with the same bound. So

```math
\lVert\text{inherited part of }G_s^{(k)}\rVert_{a'}\le C_jL^{\frac52-\frac32-2k}\lVert G^{(k)}_{s+1}\rVert_a=C_jL^{1-2k}\lVert G^{(k)}_{s+1}\rVert_a . \tag{7.7}
```

*Generated part.* All other contributions to $H_1$, and to $H_2$, contain only the free data and, for $k=2$, the rows of degree one on the two levels. By (7.5) and Lemma 7.2 they are bounded by a constant $\beta_k$ at some positive rate, where $\beta_1$ depends on $L$ only and $\beta_2$ on $L$ and on the bounds and rates of $G^{(1)}_{s+1},G^{(1)}_s$. The average over the group in the definition of $G_s^{(k)}$ is taken over the sum of both parts. It does not change the Taylor part, by Step 1, and it does not increase the norm (7.2).

**Step 5: the scalar.** Let $\mathsf q(B)=[I_{s+1}(V(B))-\log\Lambda(B)+\log\Lambda(0)]_2=\sum_o\mathsf q_o(B)$, where $o$ runs over the coarse sites and the local terms of fine sites are attributed to their parent. The part of degree one of each invariant local term is a linear form on colour vectors that is invariant under global colour rotations, so it is zero. Hence each $\mathsf q_o$ is the lowest nonvanishing Taylor coefficient, and as in Step 4 it vanishes on gradients. Lemma 7.2 gives $\mathsf q_o(B)=\sum c_o(p,p')\langle(dB)_p,(dB)_{p'}\rangle$. There is only one invariant bilinear form on the adjoint representation, because its commutant is $\mathbb R$. Average $c_o$ over the signed permutations that fix $o$. By Step 1 this does not change $\mathsf q(B)$, and the norm does not increase. Let $\mathfrak m_{\pi\pi'}=\sum c_o(p,p')$, the sum over all plaquettes $p$ of orientation $\pi$, $p'$ of $\pi'$. If $\pi\neq\pi'$, there is an axis that belongs to exactly one of the two planes. Its reflection reverses one of the two curvatures and maps the set of all plaquettes of a given orientation onto itself, so $\mathfrak m_{\pi\pi'}=0$. Permutations give $\mathfrak m_{\pi\pi}=\mathfrak m$. By (G3) the quadratic form $\frac12\langle dB,\mathsf HdB\rangle$, written as a sum over the sites $o$ with the first plaquette based at $o$ and symmetrized, has $\mathfrak m=\frac12$. Put

```math
u_{f,s}=2\mathfrak m,\qquad I_s:=\text{the scalar with coefficients }c_o-u_{f,s}\,c_o^{\mathsf H}. \tag{7.8}
```

Then (7.4) holds, and $I_s$ has moment zero: $\sum c_o(p,p')=0$ for each pair of orientations. Since $\lvert\mathfrak m\rvert\le\lVert\mathsf q\rVert$ and $\mathsf H$ has constants $C_j$, the subtraction maps $\mathsf q$ to $I_s$ with norm at most $C_j$, if the rate is at most $c_j$.

*Inherited part.* For $o$ fine with parent $o'$ the incoming term gives $\sum c_o(p,p')\langle(\Psi dB)_p,(\Psi dB)_{p'}\rangle$. Let $p_o$ be the plaquette at $o$ with the orientation of $p$. Because of the zero moment we may subtract $\langle(\Psi dB)_{p_o},(\Psi dB)_{p'_o}\rangle$ in every term. Let $r=d(o,p)+d(o,p')$. If $r\le\sqrt L$, the difference is a sum of at most $Cr$ first differences of one factor $\Psi$, and its weighted sum over the coarse plaquettes is at most $C_jrL^{-3}L^{-2}$ by (G3). If $r>\sqrt L$, estimate the two terms separately by $C_jL^{-4}\le C_jL^{-4}(1+r)L^{-1/2}$. The output length is at most $r/L$ plus the displacements in $\Psi$ and a constant. There are $L^4$ fine sites in a cell. So with $a'\le\min\{La,\kappa_j/16\}$

```math
\lVert\text{inherited part of }I_s\rVert_{a'}\le C_j\,L^4\bigl(L^{-5}+L^{-4-\frac12}\bigr)\lVert I_{s+1}\rVert_a\le C_jL^{-1/2}\lVert I_{s+1}\rVert_a . \tag{7.9}
```

The generated part is bounded by a constant $\beta_3$ that depends on $L$ and on the bounds and rates of the graph rows on the two levels.

**Step 6: choice of the constants.** Call the rows $G^{(1)},G^{(2)},I$ the first, second and third row. For a step with $J_{s+1}=j$ the factors in (7.7), (7.9) are $C_jL^{-1}$, $C_jL^{-3}$, $C_jL^{-1/2}$. Choose $L=L(j)$ so that they are at most $\frac14$ and $L\ge3$. The condition on the rates is $a'\le\min\{La,\bar a_j\}$ with $\bar a_j>0$ that depends on $j$ only. It holds if $a'\le\min\{3a,\bar a_j\}$.

*Constant index.* For steps with $J_{s+1}=J_s=j$ choose successively for $k=1,2,3$ a rate $a_k(j)\le\bar a_j$ and a radius $B_k(j)\ge1$. $a_k(j)$ is at most the rate at which the generated part of row $k$ is bounded when the lower rows on both levels obey their bounds, and $B_k(j)\ge4\beta_k$ for the corresponding $\beta_k$. If row $k$ on level $s+1$ has norm at most $B_k(j)$ at the rate $a_k(j)$, then on level $s$ it has norm at most $\frac14B_k+\frac14B_k\le B_k$. So these bounds reproduce themselves.

*Change of the index.* Let $J_{s+1}=j+1$, $J_s=j$. The step maps rows with finite norms at positive rates to rows with finite norms at positive rates. Below this step let the index be constant. For the first row use the rate $a^{(n)}=\min\{2^na^{(0)},a_1(j)\}$ after $n$ further steps. This is allowed because $L\ge3$. The norms satisfy $\mathsf N^{(n+1)}\le\frac14\mathsf N^{(n)}+\frac14B_1(j)$, so $\mathsf N^{(n)}\le4^{-n}\mathsf N^{(0)}+\frac13B_1(j)$. After finitely many steps, whose number depends on $j$, $j+1$ and the two ratios, the first row satisfies its bound with the rate $a_1(j)$, and it keeps it. During these steps the other two rows stay finite at positive rates. From then on the generated part of the second row is bounded by its $\beta_2$, and the same argument applies to the second row, then to the third. Let $r(j)$ be the total number of steps. Take every interval of constant index longer than $r(j)+2$. For the start at $s=N$ the rows are zero, so the bounds of the index $J_N$ hold immediately. By induction from fine to coarse, at each change of index the incoming rows obey the bounds of the higher index. The maximum over the at most $r(j)$ transition steps gives $C'_j$, $c'_j$ in (i). $L(j)$ was chosen from $C_j$ alone, so no circle arises. The bound on $u_{f,s}$ follows from (7.8).

**Step 7: tori.** On a torus let $B$ be periodic and extend it to the infinite lattice. All operators in the construction ($S$, the lifts, $P_{s+1}$, $Z^{-1}$, the rows) commute with the translations by the period, combined with the boundary signs. The operator on the torus is the restriction of the operator on the infinite lattice to functions that are periodic up to the signs; for the inverses this follows from uniqueness. The same is true for $a_1,a_2$: the restriction of the infinite-lattice solution to periodic $B$ is periodic and solves the equation of the torus, whose solution is unique by (G1). So the first equation of (7.4), which is an identity of Taylor coefficients of operators, holds on the torus. A trace over the torus is $\sum_x\sum_w(\pm1)^w(\cdot)(x,x+n w)$, where $n$ is the period in sites and $w\in\mathbb Z^4$. The term $w=0$ gives the infinite-lattice density at the periodic field. The terms with $w\ne0$ are at most $C'_je^{-c'_jn_s}$ in the sense of (ii), by (7.5) with $d(u,v)\ge n_s$. The local terms $I_{s+1}$, $I_s$ and $\frac12\langle dB,\mathsf HdB\rangle$ are evaluated on the periodic extension. This proves (ii). (iii) is clear from the construction. $\square$

**Comparison with the notes.** In `overlap_occupied_stationary_dec24.md`, §§3–5 and `overlap_schedule_stationary_dec26.md`, §§2–3 the rows are fitted on each finite periodic torus, with extra labels for winding loops. There the increments on two tori differ by $\exp(-n_s^{3/4})$. With the rows of Theorem 7.1 this difference is zero, and the error of the second equation is the same size $e^{-c'_jn_s}$ for periodic and antiperiodic signs. Both versions serve the later use. The error terms are part of the interaction.

## 8. The first level

The notes quote (118.9)–(118.10) and (119.4)–(119.5) in `overlap_occupied_startup_dec24.md` and `overlap_occupied_components_dec24.md`. These are the packing (6.2), the evaluation of Lemma 6.1 and the norms of Definition 6.2. What is proved with them at the first level splits into two parts.

* *Gluino part.* The bare density contains the filled state $\Psi_{P(U)}$ of the microscopic field, while the induction uses the reference state of a repaired field $U_*$. The passage from one to the other is proved in `overlap_occupied_startup_dec24.md`, §3, with the change of filled states of `overlap_occupied_rotation_dec24.md` (in the development repository), §§1–3, and the count of `overlap_occupied_regions_dec24.md`, §§1–3. It uses from the older manuscript only the definitions just listed.
* *Gauge part.* The first density is brought into the form of the induction in `proofs/gauge/expansion.md`, Theorem 9.1. With the plaquette action $\sum_p\frac12r_p^2$ on unflagged fields the regular correction is $\lVert E_N\rVert\le C't^4$. The terms $yt^5$ and $yt^3e^{-cb}$, which the notes allow, do not occur in this normalization. That proof also contains the matter part. It uses the locality of the overlap projection and the index theorem as external facts.

The bound of the packing that is needed when the two parts are combined is Lemma 6.5.

## 9. Two open slots, the wave factor and the coupling

This section replaces the citations of (120.1)–(120.8).

### 9.1 Contraction of a two-slot term with two zero moments

**Lemma 9.1.** Let $j\ge4$ and let $E_p,E_h$ be the free ends of Lemma 5.2. Let $\mathsf P\ge2$. Let $k(\zeta)$, $\zeta\in\mathbb Z^4$, be matrices on spin and colour with $\lVert k\rVert:=\sum_\zeta(1+\lvert\zeta\rvert_1)^{\mathsf P}\lvert k(\zeta)\rvert<\infty$ and

```math
\sum_\zeta k(\zeta)=0,\qquad\sum_\zeta\zeta_\mu k(\zeta)=0\quad(\mu=1,\dots,4). \tag{9.1}
```

Then $\mathsf K(y,y')=\sum_{x,\zeta}E_p(x,y)^\dagger k(\zeta)E_h(x+\zeta,y')$ satisfies

```math
\max\Bigl\{\sup_y\sum_{y'},\sup_{y'}\sum_y\Bigr\}(1+\lvert y-y'\rvert)^{\mathsf P}\lvert\mathsf K(y,y')\rvert\le C_jL^{-1}\lVert k\rVert . \tag{9.2}
```

*Proof.* Let $(T_u\phi)(x)=\phi(x+u)$ and $\nabla_\mu=T_{\hat\mu}-1$. For any product $\nabla^i$ with $i\le2$, (5.1) and $1+\lvert x/L-y'\rvert\le(1+\lvert(x+u)/L-y'\rvert)(1+\lvert u\rvert/L)$ give

```math
\sup_y\sum_{y'}(1+\lvert y-y'\rvert)^{\mathsf P}\sum_x\lvert E_p(x,y)\rvert\,\lvert(T_u\nabla^iE_h)(x,y')\rvert\le C_jL^{\frac52-\frac32-i}\Bigl(1+\frac{\lvert u\rvert}L\Bigr)^{\mathsf P}=C_jL^{1-i}\Bigl(1+\frac{\lvert u\rvert}L\Bigr)^{\mathsf P}, \tag{9.3}
```

and the same with the roles of $y,y'$ exchanged. By (9.1) we may replace $T_\zeta$ in $\mathsf K$ by $\mathsf R_\zeta=T_\zeta-1-\sum_\mu\zeta_\mu\nabla_\mu$. Let $\mathsf r=\lvert\zeta\rvert_1\geq1$. Go from $0$ to $\zeta$ by unit steps. A step in the direction $+\hat\mu$ from $u$ contributes $T_u\nabla_\mu$, a step in the direction $-\hat\mu$ contributes $-T_{u-\hat\mu}\nabla_\mu$. The difference of $T_u\nabla_\mu$ and $\nabla_\mu$ is $(T_u-1)\nabla_\mu$, a sum of $\lvert u\rvert_1$ terms $\pm T_{u'}\nabla_\nu\nabla_\mu$. So $\mathsf R_\zeta$ is a sum of at most $\mathsf r(\mathsf r+1)/2\le\mathsf r^2$ such terms with $\lvert u'\rvert_1\le\mathsf r$. If $\mathsf r\le L$, (9.3) with $i=2$ gives the cost $C_j\mathsf r^2L^{-1}$. If $\mathsf r>L$, estimate the three parts of $\mathsf R_\zeta$ separately. They cost $C_jL(1+\mathsf r/L)^{\mathsf P}$, $C_jL$ and $C_j\mathsf r$. Since $\mathsf P\ge2$ and $\mathsf r>L$, each is at most $C_jL^{-1}\mathsf r^{\mathsf P}$. Sum over $\zeta$. $\square$

No moment of $k$ higher than $\mathsf P$ is used, and this moment is contained in the norm of Definition 6.2. Therefore the estimate can be iterated. For a two-slot term of a regular array the position of the pair is first averaged over translations; this is `overlap_order_integration_dec26.md`, §6 and `overlap_occupied_inherited_dec24.md`, §§3–4.

### 9.2 The kinetic reading and the wave factor

At $U=1$ let $k_E(\zeta)$ be the sum of the coefficients of all terms of a regular array $E$ with one creating slot at $x$ and one removing slot at $x+\zeta$, averaged over $x$. It is a spin matrix times the unit matrix of colour. Put $\mathsf P_E(p)=(1-P_s(p))\bigl(\sum_\zeta e^{ip\cdot\zeta}k_E(\zeta)\bigr)P_s(p)$. Let $E=E_<+E_>$, where $E_<$ contains the terms with cover number $<\mathsf m$, and let $T_\mu=\frac i2P_+\gamma_\mu P_-$. Then $\operatorname{Tr}T_\mu^\dagger T_\nu=\frac14\operatorname{Tr}P_-\gamma_\mu\gamma_\nu P_-=\frac12\delta_{\mu\nu}$.

**Lemma 9.2.** Let $E$ be covariant under the signed permutations of the axes and quaternionic. Then $\mathsf P_{E_<}(0)=0$ and $\partial_\mu\mathsf P_{E_<}(0)=J_<(E)\,T_\mu\otimes1$ with one real number $J_<(E)$.

*Proof.* Short supports do not wind around the torus, so on them the boundary signs can be removed and all lattice rotations act. $P_s(0)=P_-$, so $\mathsf P_{E_<}(0)=\sum_\mu\kappa_\mu T_\mu$, because the four $T_\mu$ are a basis of the maps from $P_-\mathbb C^4$ to $P_+\mathbb C^4$. The rotation that reverses the axes $\mu,\nu$ maps $T_\mu$ to $-T_\mu$, so $\kappa_\mu=0$. Since the value vanishes, the first derivative at zero does not contain derivatives of $P_s$ and is $P_+(\sum_\zeta i\zeta_\mu k(\zeta))P_-=\sum_\nu\kappa_{\mu\nu}T_\nu$. For $\nu\ne\mu$ the reversal of $\mu$ and of a third axis gives $\kappa_{\mu\nu}=0$. Permutations give $\kappa_{\mu\mu}=J_<$. The $\gamma_\mu$ and $k(\zeta)$ are quaternionic. So both $T_\mu$ and $\sum_\zeta i\zeta_\mu k(\zeta)$ anticommute with $J$, because of the factor $i$, and $J_<$ is real. $\square$

Let $q>0$ be such that $\pm q\,n$ with $n=(1,1,1,1)$ are momenta of the gluino. (If only one axis is antiperiodic, take $n=e_0$ and the same formula.) Define

```math
W(E)=\tfrac23\operatorname{Tr}\Bigl[(T_0^\dagger\otimes1)\,\frac{\mathsf P_E(qn)-\mathsf P_E(-qn)}{2q}\Bigr]. \tag{9.4}
```

**Lemma 9.3.** Let $\mathsf P\ge2$. There is $C_w=C_w(j)$ with $\lvert W(E)\rvert+\lvert J_<(E)\rvert\le C_wh^{-2}\lVert E\rVert_A$ and $\lvert W(E)-J_<(E)\rvert\le C_wh^{-2}(q+e^{-A\mathsf m})\lVert E\rVert_A$.

*Proof.* A two-slot term with anchor $o$ has $\lvert\zeta\rvert\le2d_o(I)$ and weight $h^2$. There is one anchor per site. So $\sum_\zeta(1+\lvert\zeta\rvert)^2\lvert k_E(\zeta)\rvert\le Ch^{-2}\lVert E\rVert_A$, and for $E_>$ there is the additional factor $e^{-A\mathsf m}$. $P_s$ has two bounded derivatives by (F2). Hence $\mathsf P_E$ has two derivatives bounded by $C_jh^{-2}\lVert E\rVert_A$. The quotient in (9.4) is a mean of first derivatives. For $E_<$ it differs from $\sum_\mu\partial_\mu\mathsf P_{E_<}(0)$ by at most $q$ times a second derivative, and $\frac23\cdot3\cdot\operatorname{Tr}T_0^\dagger\sum_\mu J_<T_\mu=J_<$. For $E_>$ estimate by the first derivative. $\square$

**Lemma 9.4.** The response of the free filled state to the wave factor is the two-slot symbol $\mathcal D(p)=-(1-P_s(p))P_+P_s(p)$. It satisfies $\mathcal D(0)=0$, $\partial_\mu\mathcal D(0)=-T_\mu$ and $\lvert1+W(\mathcal D)\rvert\le C_jq$.

*Proof.* The symbol is the remark after Corollary 4.3. $P_s(p)=P_-+\frac i2\Gamma\sum_\mu\gamma_\mu p_\mu+O(p^2)$, which follows from (F3) and the residue of the pole of $\mathsf X_s$ (`overlap_schedule_bands_dec26.md`, §3). At $p=0$ only the derivative of the last factor contributes, and $P_+\partial_\mu P_s(0)=\frac i2P_+\gamma_\mu=T_\mu$. The last claim is the argument of Lemma 9.3. $\square$

**Proposition 9.5 (wave factor).** Let $F(z)$ be a family of regular arrays, holomorphic in $\lvert z\rvert\le g$, covariant and quaternionic for real $z$, with numbers $\mathsf f,\epsilon\geq0$ such that

```math
\lVert F(0)\rVert_A\le\mathsf f,\qquad\lVert\mathcal D\rVert_A\le C_jh^2,\qquad\lVert F(z)-F(0)-z\mathcal D\rVert_A\le\epsilon\lvert z\rvert . \tag{9.5}
```

Let $C_jq\le\frac1{32}$, $C_wh^{-2}\epsilon\le\frac1{32}$ and $r_z:=32C_wh^{-2}\mathsf f\le g$. Then there is exactly one $z_*$ with $\lvert z_*\rvert\le r_z/2$ and $W(F(z_*))=0$. It satisfies $\lvert z_*\rvert\le3C_wh^{-2}\mathsf f$ and $\lVert F(z_*)\rVert_A\le C'_j\mathsf f$ with $C_j'$ independent of $L$ and $h$. It is real if $F$ is real, and holomorphic along holomorphic families of $F$. If in addition $q\le e^{-A\mathsf m}$, one can change $F(z_*)$ by a two-slot array of norm at most $C''_j\mathsf f$ so that $\mathsf P_F$, hence $W$, does not change and $J_<$ becomes zero.

*Proof.* If $\mathsf f=0$ take $z_*=0$ (uniqueness as below). Let $\phi(z)=z+W(F(z))=W(F(0))+z(1+W(\mathcal D))+W(F(z)-F(0)-z\mathcal D)$. For $\lvert z\rvert\le r_z$ each term is at most $r_z/32$. So $\lvert\phi\rvert\le\frac3{32}r_z$, and by Cauchy's estimate $\lvert\phi'\rvert\le\frac3{16}$ for $\lvert z\rvert\le r_z/2$. $\phi$ is a contraction of this disk into itself. The fixed point is the limit of the iteration from zero, which gives uniqueness, reality and holomorphy, and $\lvert z_*\rvert\le\frac3{32}r_z$. Then $\lVert F(z_*)\rVert_A\le\mathsf f+\lvert z_*\rvert(C_jh^2+\epsilon)$. For the last claim let $Z=J_<(F(z_*))$. By Lemma 9.3 and $W=0$, $\lvert Z\rvert\le2C_wh^{-2}e^{-A\mathsf m}\lVert F(z_*)\rVert_A$. The nearest-neighbour term with the symbol $\sigma(p)=-\sum_\mu T_\mu\sin p_\mu$ has $J_<=-1$. Add $Z\sigma$ on short supports and subtract the same term on supports enlarged to cover number $\mathsf m$. The total kernel does not change, and the new short coefficient is $J_<-Z=0$. The cost is at most $C_jh^2e^{A\mathsf m}\lvert Z\rvert$. $\square$

The hypotheses (9.5) are the output of the integration step. Their proof is in `overlap_occupied_wave_dec24.md`, §2 and `overlap_schedule_step_dec26.md`, §3. The indicator functions of the two copies are treated in `overlap_occupied_wave_dec24.md`, §3.

### 9.3 The coupling

Let $f_i$ be the scalar terms (no slots) of a regular array $E$, with anchors $o_i$. They are gauge invariant, and $E$ is covariant under the signed permutations. For $U=e^a$ write $f_i(a)$.

**Lemma 9.6.** (a) $Df_i(0)=0$. $D^2f_i(0)$ vanishes if one argument is a gradient, and on affine potentials it depends only on their constant curvature: $D^2f_i(0)[a,a]=B_i(F,F)$, $F=da$.
(b) $\sum_{i\text{ short},\,o_i=o}B_i(F,F)=d_{\rm loc}\sum_{\mu<\nu}\lvert F_{\mu\nu}\rvert^2$ with one real number $d_{\rm loc}$, and $\sum_{o_i=o}\lvert B_i\rvert\le Ct^{-2}\lVert E\rVert_A$. In particular $\lvert d_{\rm loc}\rvert\le Ct^{-2}\lVert E\rVert_A$.

*Proof.* (a) A linear form on colour vectors that is invariant under global rotations vanishes. Then the second derivative is the lowest nonvanishing Taylor term and vanishes on gradients, as in Step 4 of §7. An affine potential $a_\nu(x)=c_\nu+\sum_\rho c_{\nu\rho}(x-o)_\rho$ is a gradient if $c_{\nu\rho}$ is symmetric in $\nu,\rho$. (b) The sum is invariant under global colour rotations and signed permutations. The argument for $\mathfrak m$ in Step 5 of §7 applies. A potential with curvature of size one and no constant part is at most $C(1+d(o,e))\le Ct^{-1}\cdot t(1+d(o,e))^{\mathsf P}$. This is $Ct^{-1}$ times an admitted direction of Definition 6.2. $\square$

For the terms of all sizes take $q>0$ with $qn_s\in2\pi\mathbb Z$, $q<\pi$, a unit vector $X\in\mathfrak{su}(2)$ and the periodic potential $A_q(u,\mu)=\delta_{\mu1}X\sin(qu_0)/q$. For a gauge invariant functional $E$ let $G_q(E)=n_s^{-4}D^2E(0)[A_q,A_q]$, and $\kappa_q=G_q(S_{\mathrm{cl},s})$.

**Lemma 9.7.** (a) $\kappa_q\ge c_j>0$. (b) Let $\mathsf P\ge2$. If the second derivative of every short scalar term of $E$ vanishes on affine potentials, then $\lvert G_q(E)\rvert\le Ct^{-2}(q+e^{-A\mathsf m})\lVert E\rVert_A$.

*Proof.* (a) $\kappa_q=n_s^{-4}\langle dA_q,\mathsf H\,dA_q\rangle$ with $\mathsf H\ge c_j$ by (G3) and `linear-flow.md`, Theorem 1(b). The only curvature is $2\sin(\frac q2)\cos(q(u_0+\frac12))X/q$. The mean of its square is $2\sin^2(\frac q2)/q^2\ge2/\pi^2$, since $0<q<\pi$ and $q\in\frac{2\pi}{n_s}\mathbb Z$. (b) Fix a term with anchor $o$. Let $r_1(u)\in(-\frac{n_s}2,\frac{n_s}2]$ represent $u_1-o_1$ modulo $n_s$ and let $\phi(u)=X\sin(qo_0)r_1(u)/q$. All potentials are multiples of $X$, so gauge transformations act on them by $A\mapsto A-d\phi$ exactly. On links that do not cross the cut of $r_1$ the new potential is $X(\sin(qu_0)-\sin(qo_0))/q$, at most $d(o,u)$ in modulus. On links that cross the cut it is at most $n_s/q+d\le Cn_s^2$, and there $d(o,u)\ge\frac{n_s}2-1$. So it is at most $C(1+d)^2$ everywhere, and the second derivative of any term is at most $Ct^{-2}\lvert f\rvert_o$. For long terms the norm contains $e^{A\mathsf m}$. For a short term the cut is not met. Write the potential as the affine one, $X\cos(qo_0)(u_0-o_0)$ in the direction $1$, plus a remainder of modulus at most $Cq(1+d)^2$. The second derivative vanishes on the pair of affine potentials, and the other parts are at most $Ct^{-2}q\lvert f\rvert_o$. Sum over the terms with a given anchor and divide by the number of sites. $\square$

**Proposition 9.8 (coupling).** Suppose that $S_{\mathrm{cl},s}$ is a sum of gauge invariant local terms, covariant as a family, with $\lVert S_{\mathrm{cl},s}\rVert_{A'}\le C_jt^2$ for the exponents $A'\le2A$ (without a flag in the support). Let $q\le e^{-A\mathsf m}$. Then there are constants $c_i$, numbers $d_{\rm loc}$, $d_q$ and a scalar array $E'$ with the following properties, as Taylor polynomials of degree two at $U=1$ and with equal functions on fields without flags:

```math
\sum_if_i=\sum_ic_i+(d_{\rm loc}-d_q)\,S_{\mathrm{cl},s}+E',\qquad
\lvert d_{\rm loc}\rvert+\lvert d_q\rvert\le C_jt^{-2}\lVert E\rVert_A,\qquad\lVert E'\rVert_A\le C_j\lVert E\rVert_{A}, \tag{9.6}
```

every short term of $E'$ vanishes at $U=1$ and has vanishing second derivative on affine potentials, and $G_q(E')=0$. Consequently $e^{-\beta S_{\mathrm{cl},s}+E}=e^{\sum c_i}\,e^{-(\beta-\Delta)S_{\mathrm{cl},s}+E'}$ with $\Delta=d_{\rm loc}-d_q$.

*Proof.* Put $c_i=f_i(0)$ for short terms. For $o$ let $\mathcal C_{\mu\nu}(o)$ be the mean of the four signed plaquette components (Lie algebra parts) around $o$ in the plane $\mu\nu$; on an affine potential its linear part is $F_{\mu\nu}$. Replace a short $f_i$ by $f_i-c_i-\frac12B_i(\mathcal C(o_i),\mathcal C(o_i))$. This has the two zeros. $\lvert B_i\rvert\le Ct^{-2}\lvert f_i\rvert$ and $\mathcal C$ with its derivatives is at most $Ct$, so the cost is at most $C_j\lVert E\rVert_A$. By Lemma 9.6(b) the subtracted terms add up to $\frac12d_{\rm loc}\sum_o\sum_{\mu<\nu}\lvert\mathcal C_{\mu\nu}(o)\rvert^2$. For a term $s_\alpha$ of $S_{\mathrm{cl},s}$ let $B^\alpha$ be its form on constant curvatures. Their sum at an anchor is the unit form, since $\mathsf H(p{=}0)=1$. So $\frac12\sum_o\lvert\mathcal C(o)\rvert^2-S_{\mathrm{cl},s}=\sum_\alpha\{\frac12B^\alpha(\mathcal C,\mathcal C)-s_\alpha\}$. Each term in braces vanishes at $1$ and on affine potentials to second order. Multiplied by $d_{\rm loc}$ their norm is at most $C_j\lvert d_{\rm loc}\rvert t^2\le C_j\lVert E\rVert_A$. The sum of the replaced $f_i$ and of these terms is an array $E_1$ with $\sum f_i=\sum c_i+d_{\rm loc}S_{\mathrm{cl},s}+E_1$. Put $d_q=-G_q(E_1)/\kappa_q$ and $E'=E_1+d_qS_{\mathrm{cl},s}$, where the terms of $d_qS_{\mathrm{cl},s}$ are placed on supports with cover number at least $\mathsf m$. Then $G_q(E')=0$ and the short terms are those of $E_1$. By Lemma 9.7 $\lvert d_q\rvert\le C_jt^{-2}e^{-A\mathsf m}\lVert E_1\rVert_A$. The enlargement of the supports costs $e^{A\mathsf m}$. $\square$

The sign of (9.6) and the identity of the exponentials hold on fields without flags in the supports. The change of the indicator functions, that is the terms that go to the exceptional array, is treated in `overlap_occupied_reset_dec24.md`, §§2–3 and in `overlap_order_normalization_dec26.md`, §§2–3. With $\lVert E\rVert_A\le C_jw_s/L$ and $w_s=x_{s+1}^{-1/2}t_s$ one obtains $\lvert\Delta\rvert\le C_jw_s/(Lt_s^2)$, which is the trial range that `overlap_occupied_screening_dec24.md`, §5 takes from (120.4).

## 10. The screening sum

Let $v_s$ be the stationary state (7.3) on a torus with antiperiodic gluino in at least one direction. For small $B$ let $\mathsf W_s(B)=-\log\langle\Omega_+,v_s(e^B)\rangle$. The scalar product is not zero at $B=0$, since no momentum of the gluino vanishes.

**Lemma 10.1.** Let $\Pi_s(B)=D^2\mathsf W_s(0)[B,B]$. With $a_1(B)$ the linear response of the fine field,

```math
\Pi_s(B)+u_{f,s}\langle dB,\mathsf H\,dB\rangle=\Pi_{s+1}(a_1(B))+\mathsf e(B),\qquad\lvert\mathsf e(B)\rvert\le C_j'e^{-c_j'n_s}\,n_s^4\sup_e\lvert B_e\rvert^2 . \tag{10.1}
```

*Proof.* By Proposition 2.1(b), $\langle\Omega'_+,\mathcal C_Sv_{s+1}(V(B))\rangle=\langle\Omega_+,v_{s+1}(V(B))\rangle$. By Theorem 5.7 and the first equation of (7.4), which holds on the torus by Theorem 7.1(ii), $\mathcal C_Sv_{s+1}(V(B))=e^{-I_{s+1}(V(B))+\log\Lambda(B)+I_s(U)}v_s(U)$ up to terms of third order in $B$. Take $-\log\langle\Omega_+,\cdot\rangle$ and the second equation of (7.4). The result is $\mathsf W_s(B)-\mathsf W_{s+1}(V(B))=-u_{f,s}\frac12\langle dB,\mathsf HdB\rangle+\mathrm{const}+\text{winding terms}+O(B^3)$. The first derivative of $\mathsf W_{s+1}$ at zero vanishes, by invariance under colour rotations, so $a_2(B)$ does not contribute. Differentiate twice. $\square$

For $q=2\pi/n_s$ let $\mathcal J_s$ be the sum of $\Pi_s$ over the waves $X\cos(qu_0)$, $X\sin(qu_0)$ in the direction $1$, divided by $n_s^4q^2$. The following two estimates are proved in the notes, with Theorem 7.1 in place of the quoted Lemma 119.1:

```math
\Bigl\lvert\mathcal J_s-\frac2{3\pi^2}\log n_s\Bigr\rvert\le C'_j,\qquad\lvert\mathcal J_s+u_{f,s}-\mathcal J_{s+1}\rvert\le C'_j\,\frac{1+\log n_s}{n_s}. \tag{10.2}
```

The first is `overlap_occupied_screening_dec24.md`, §§2–3 (antiperiodic time) and `overlap_schedule_stationary_dec26.md`, §4 with `overlap_order_kernels_dec26.md`, §5 (four antiperiodic axes). The second follows there from an identity of the type (10.1) and from `linear-flow.md`, Theorem 2(b): the wave of momentum $q$ becomes at level $s+1$ the wave of momentum $q/L$ with amplitude $L^{-1}(1+O(q))$, the other aliases have amplitudes $O(q^{j})$, and $n_{s+1}^4(q/L)^2L^{-2}=n_s^4q^2$. The coefficient is $\frac{2\pi^2}{(2\pi)^4}\cdot8\cdot\bigl(\frac{16}{24}-\frac{16}8+\frac84\bigr)=\frac2{3\pi^2}$, with $\overline{\omega_1^4}=\frac18$, $\overline{\omega_0^2\omega_1^2}=\frac1{24}$, $\overline{\omega_1^2}=\frac14$ on the unit sphere in $\mathbb R^4$ and $\operatorname{Tr}T^2=8$ in the adjoint representation.

**Lemma 10.2.** If (10.2) holds for $i\le s<t$ and $C'_{J_{s+1}}(1+\log n_s)\le n_s^{1/2}$, then

```math
\Bigl\lvert\sum_{s=i}^{t-1}u_{f,s}-\frac2{3\pi^2}\log\frac{n_t}{n_i}\Bigr\rvert\le C'_{J_i}+C'_{J_t}+3\,n_i^{-1/2}.
```

*Proof.* Sum the second estimate. The $\mathcal J$ telescope and $\sum_{s\ge i}n_s^{-1/2}\le n_i^{-1/2}/(1-3^{-1/2})$. Use the first estimate at the two ends only. $\square$

## 11. Instruction field, cells and trees

The repair of rough fields (`overlap_occupied_repair_dec24.md`, §1, `overlap_spin_repair_dec25.md`) uses from the older manuscript a random colouring with finite range of dependence, (118.3)–(118.4) and Lemma 118.2, a decomposition of the torus into boxes, §118.1, and a finite list of trees, §118.3. We prove these three facts.

### 11.1 A finitely dependent colouring of a cycle

Words have letters in $\{1,2,3,4\}$. For a word $u$ let $\hat u_i$ be the word without its $i$th letter. Define $\mathsf B(\emptyset)=1$ and, for linear words, $\mathsf B(u)=\sum_i\mathsf B(\hat u_i)$ if no two neighbouring letters are equal, $\mathsf B(u)=0$ otherwise. For cyclic words of length at least two put $\mathsf C(xy)=2$ if $x\ne y$, $\mathsf C(xx)=0$, and for length $\ge3$ $\mathsf C(u)=\sum_i\mathsf C(\hat u_i)$ if no two cyclically neighbouring letters are equal, $\mathsf C(u)=0$ otherwise. $\mathsf C$ is invariant under rotations, reversal and permutations of the letters.

**Theorem 11.1.** For $n\ge2$ let $\mathbb P_n$ be the probability law on $\{1,2,3,4\}^{\mathbb Z/n}$ proportional to $\mathsf C$. Neighbouring letters are different almost surely. If $A_1,\dots,A_k\subset\mathbb Z/n$ are sets such that no element of one is equal or adjacent to an element of another, the restrictions to $A_1,\dots,A_k$ are independent.

This colouring is due to A. Holroyd, T. Hutchcroft and A. Levy, *Finitely dependent cycle coloring*, Electron. Commun. Probab. 23 (2018), no. 64, following A. Holroyd and T. Liggett, *Finitely dependent coloring*, Forum Math. Pi 4 (2016), e9. For completeness we give a proof.

*Proof.* *Claim 1:* $\sum_a\mathsf C(ua)=6\,\mathsf B(u)$ for every linear word $u$ of length $m\ge1$. For $m=1$ both sides are $6$. Let $m\ge2$ and denote the left side by $\mathsf T(u)$. If $u$ has equal neighbours, both sides vanish. Otherwise only $a\notin\{u_1,u_m\}$ contribute, and $\mathsf C(ua)=\mathsf C(u)+\sum_i\mathsf C(\hat u_ia)$. For $1<i<m$ the sum of $\mathsf C(\hat u_ia)$ over these $a$ is $\mathsf T(\hat u_i)$, since the other terms vanish. For $i=1$ it is $\mathsf T(\hat u_1)-\mathsf C(\hat u_1u_1)=\mathsf T(\hat u_1)-\mathsf C(u)$ by rotation invariance (if $u_1=u_m$, both $\mathsf C(\hat u_1u_1)$ and $\mathsf C(u)$ vanish). The same holds for $i=m$. If $u_1\ne u_m$, there are two admitted $a$, and the terms with $\mathsf C(u)$ add up to $2-1-1=0$. If $u_1=u_m$, $\mathsf C(u)=0$. So $\mathsf T(u)=\sum_i\mathsf T(\hat u_i)$, the recursion of $\mathsf B$. *Claim 2:* for linear words $u,w$ of lengths $m,m'$, $\sum_a\mathsf B(uaw)=\mathsf d_{m,m'}\mathsf B(u)\mathsf B(w)$ with numbers $\mathsf d_{m,m'}>0$. For $m=m'=0$ the sum is $4$. If $u$ is empty and $w$ is proper, three letters $a$ are admitted, $\mathsf B(aw)=\mathsf B(w)+\sum_i\mathsf B(a\hat w_i)$, and the term $i=1$ gives $-\mathsf B(w)$ as above. So the sum is $2\mathsf B(w)+\sum_i\mathsf d_{0,m'-1}\mathsf B(\hat w_i)=(2+\mathsf d_{0,m'-1})\mathsf B(w)$. If both are nonempty and proper, let $x$ be the last letter of $u$ and $x'$ the first of $w$. The terms with $\mathsf B(uw)$ have the total coefficient $2-1-1=0$ if $x\neq x'$, and $\mathsf B(uw)=0$ if $x=x'$. So the sum is $\sum_i\mathsf d_{m-1,m'}\mathsf B(\hat u_i)\mathsf B(w)+\sum_i\mathsf d_{m,m'-1}\mathsf B(u)\mathsf B(\hat w_i)=(\mathsf d_{m-1,m'}+\mathsf d_{m,m'-1})\mathsf B(u)\mathsf B(w)$.

*Conclusion.* Follow the cycle. Between an element of one set and the next element of a different set there is at least one position that belongs to no set. Choose one such position for each change. The chosen positions cut the cycle into arcs, each of which meets only one of the sets. By Claim 1 for the first chosen position and Claim 2 for the others, the sum of $\mathsf C$ over the letters at the chosen positions is a constant times the product of $\mathsf B$ of the arcs. So the restrictions to the arcs are independent. If there is no change of set, there is nothing to prove. $\square$

**Corollary 11.2.** Let $r\ge1$ and $n>2r$. On the torus $\Lambda=(\mathbb Z/n)^4$ there is a random field $\chi$ with values in a finite set that depends only on $r$, such that $\chi(x)\ne\chi(x')$ if $0<d(x,x')\le r$, the restrictions to sets with mutual distances $>r$ are independent, and the law is invariant under translations and, with the corresponding permutation of the components of $\chi$, under signed permutations of the axes.

*Proof.* Consider the classes $\{v,-v\}$ of displacements with $0<\lvert v\rvert\le r$. For each class the translation by $v$ decomposes $\Lambda$ into cycles, of equal length at least three since $2v\ne0$. Put independent colourings of Theorem 11.1 on all cycles of all classes. The law of a cycle does not depend on its orientation or starting point. Let $\chi(x)$ be the family of the letters at $x$ in the cycles through $x$. If $x'=x\pm v$, the letters for the class of $v$ differ. In a given cycle two sites that are adjacent differ by $\pm v$, so sites from sets with distance $>r$ are neither equal nor adjacent, and Theorem 11.1 applies to each cycle. A signed permutation maps cycles of the class $v$ to cycles of the class of its image. $\square$

`overlap_spin_repair_dec25.md`, §1 constructs from such a field, by adding independent marks, a finite *rank* of the sites that is distinct within a given distance and covariant without a permutation of components. Corollary 11.2 is the input that it needs there.

### 11.2 Decomposition into boxes

**Proposition 11.3.** Let $C_0\in\mathbb N$, $K_0=32\cdot201^4$, $H=(K_0+1)C_0$, and let $n>1000H$. Let $\chi$ be a function on $\Lambda=(\mathbb Z/n)^4$ with values in $\{1,\dots,\mathsf q\}$ that takes different values at different sites with distance at most $300H$. There is a decomposition of the torus $(\mathbb R/n\mathbb Z)^4$ into finitely many pairwise disjoint relatively open boxes ("cells") of dimensions $0,\dots,4$ with sides parallel to the axes, such that

(a) every side of every cell has integer end points and a length in $[C_0,4H]$;
(b) the boundary of each cell is a union of cells of lower dimension;
(c) every elementary square of the lattice lies in the closure of a cell of dimension four, and the midpoint of every bond lies in exactly one cell;
(d) the cells that meet a ball of radius one are determined by $\chi$ in the ball of radius $\mathsf R=\mathsf R(\mathsf q,H)$ with the same centre. The construction commutes with translations and signed permutations of the axes that act on $\chi$ by transport.

*Proof.* *Centres.* Go through the values $1,\dots,\mathsf q$. At its turn a site is accepted if no accepted site lies within distance $H$. Sites with the same value are more than $300H$ apart and do not influence each other. In the end every site has an accepted *centre* within distance $H$, and different centres have distance $>H$. A ball of radius $100H$ contains at most $201^4$ centres, since the cubes of side $H$ around them are disjoint.

*Widths.* Go through the centres in the order of $\chi$. Give the centre $c$ the least integer $\mathsf w_c\in[H,2H]$ such that for each axis $\mu$, all signs $\epsilon,\epsilon'$ and all earlier centres $c'$ within distance $90H$ the face coordinates satisfy $\lvert(c_\mu+\epsilon\mathsf w_c)-(c'_\mu+\epsilon'\mathsf w_{c'})\rvert\ge C_0$. Each condition excludes at most $2C_0-1$ integers. There are at most $16\cdot201^4$ conditions, which exclude at most $32\cdot201^4C_0=K_0C_0<H$ values. So $\mathsf w_c$ exists. Let $\mathsf Q_c=c+[-\mathsf w_c,\mathsf w_c]^4$. These cubes cover the torus. We use the word *coordinate* for a pair (axis $\mu$, value $c_\mu\pm\mathsf w_c$), and $c$ is its *parent*. Two different coordinates of the same axis whose parents are within $90H$ differ by at least $C_0$. (For the same parent the difference is $2\mathsf w_c$.) So near a given point the parent of a coordinate is unique.

*Four-dimensional cells.* A point belongs to the *domain* of the earliest centre $c$ with $x\in\mathsf Q_c$. Cut $\mathsf Q_c$ by all hyperplanes given by the coordinates of the centres within $4H$ of $c$. All cubes that meet $\mathsf Q_c$ belong to such centres. So each open box of this grid is contained in, or disjoint from, every other cube, and it belongs to one domain. The boxes in the domain of $c$, for all $c$, are the four-dimensional cells. Their sides are differences of coordinates of one axis, hence at least $C_0$, and at most $4H$.

*Three-dimensional cells.* Let $\mathcal B_3$ be the union of the boundaries of the four-dimensional cells. It is a union of three-dimensional pieces of hyperplanes. At a generic point $x$ of a piece in the hyperplane $x_\mu=a$ two four-dimensional cells meet, one on each side, and $a$ is a face value of both. Its parent $c$ is unique. If one of these cells lies in the domain of $c_1$, then $\lvert x-c_1\rvert\le2H$ and $\lvert c-c_1\rvert\le4H$, and the parents of all coordinates that cut the domain of $c_1$ are within $4H$ of $c_1$, so within $8H$ of $c$. Cut the piece by all coordinates of the other three axes with parents within $8H$ of $c$. The resulting open three-dimensional boxes that lie in $\mathcal B_3$ are the three-dimensional cells. Since the grid contains all coordinates of the adjacent four-dimensional cells, such a box is either contained in the closed face of an adjacent cell or disjoint from it. So $\mathcal B_3$ is the union of the closures of these boxes, and the boundary of each four-dimensional cell is a union of them.

*Lower dimensions.* A two-dimensional piece lies in the intersection of two hyperplanes with parents $c,c'$. At a generic point of the piece the adjacent three-dimensional cells lie in one of these two hyperplanes, and their grids consist of parents within $8H$ of $c$ or of $c'$. Cut the piece by the coordinates of the other two axes with parents within $8H$ of $c$ *or* $c'$. For one-dimensional pieces take the union for the three parents, and the zero-dimensional cells are the remaining points. As before the boundary of a cell is a union of cells of lower dimension. All parents that occur near a point $x$ are within $20H$ of $x$, so any two are within $90H$ of each other and the distances of different coordinates are at least $C_0$. A side of a lower-dimensional cell is contained in a side of an adjacent cell of higher dimension, so it is at most $4H$. This proves (a), (b).

(c) All coordinates are integers. So each unit cube of the lattice lies in the closure of one four-dimensional cell, and an elementary square lies in a unit cube. The cells partition the torus. (d) A decision about a centre or a width depends on decisions with smaller $\chi$ within distance $100H$. There are at most $\mathsf q$ such steps for each of the two passes. All rules use only distances, the order of $\chi$ and unordered sets of coordinates. $\square$

With this proposition the construction of `overlap_occupied_repair_dec24.md`, §1 is complete. The proof there that boundary frames extend over cells of dimension $1,2,3$ uses only that the sides of the cells lie between $C_0$ and $4H$. Boundaries of four-dimensional cells are never extended.

### 11.3 Trees

**Lemma 11.4.** Let the ratio $L$ be odd and let $\mathcal T$ be a tree in the cell $\{-\frac{L-1}2,\dots,\frac{L-1}2\}^4$, rooted at $0$, that contains all sites of the cell. Let $\mathsf G$ be the group of the $384$ signed permutations. The list $(\gamma\mathcal T)_{\gamma\in\mathsf G}$ is closed under $\mathsf G$. If each cell independently receives a uniformly distributed element of this list, the law of the family of trees is invariant under translations by coarse sites and under signed permutations about coarse sites. The same holds for signed permutations about points with all coordinates in $\frac12+\mathbb Z$ in coarse units.

*Proof.* $\gamma'\gamma\mathcal T$ is in the list, and multiplication by $\gamma'$ preserves the uniform law. All these symmetries map cells to cells and centres to centres, because $L$ is odd. $\square$

So the closure of the list of trees, which `overlap_antiperiodic_hierarchy_dec25.md`, §4 reports as asserted but not checked in the source, holds by the choice of the list. It suffices to start from one tree of depth at most $2(L-1)$, for example the coordinate tree.

## 12. Where each citation is proved now

"§" with a number below 12 refers to this file. "Note" means that the citing note proves the statement itself; the section is given. The notes `overlap_occupied_{repair,rotation,integrand,cancellation}_dec24.md` are in the development repository only (`n1/research/overlap_adjoint_20261205/`).

| Citing note | November number | Used as | Proved now in |
|---|---|---|---|
| `full_action_covariance`, `full_action_lorentz`, `joint_covariance_interaction`, `joint_stress_freedom`, `joint_stress_real`, `joint_stress_scope`, `joint_stress_symmetric`, `joint_stress_transport`, `physical_current_line`, `physical_current_normalization` | Prop. 118.6 | order of insertions, shared variables, transfer of an insertion through all steps | Theorems 3.2, 3.4 |
| the same ten notes | Lemma 118.7 | support of a transferred insertion, factorization at a distance | Theorem 3.5 (exact, towards the fine level); Prop. 6.7 (towards the coarse level, exponentially small remainder, under its hypothesis) |
| `occupied_words` | §116.5, (116.10)–(116.11), §118, (118.1) | the integral over the gluino as a filled state, ordered words | Note §§1–2 (with `occupied_words_erratum`); Prop. 1.3 |
| `occupied_lifts` | §§117–120 | representative of the arrays, two short readings | Note §§1–3; definitions in 6.1–6.2, readings in Lemmas 9.2, 9.6 |
| `occupied_bands`, `schedule_bands`, `order_kernels` | (118.5), (118.12) | average with several boxes, its free projection | Lemma 2.2; free projection: `schedule_bands` §§2–3, `occupied_bands` §2, `order_kernels` §2; ends: Lemmas 5.1, 5.2 |
| `occupied_bands` | (118.6) | positive projection of a lifted matrix | §5.3 with Lemma 5.6 |
| `occupied_determinant` | (118.8), (118.13)–(118.14), §119 | graph over a filled state, square transfer | Note §§1–3; Theorem 4.2, Cor. 4.3 |
| `occupied_curvature` | (118.14), §119, Lemma 119.2, (119.18)–(119.21) | contraction in a curved field, bounds for slots | Theorem 4.2(c), Theorem 5.7, Lemma 6.4; Note §§2–4 with explicit powers of $L$ |
| `occupied_determinant`, `schedule_bands`, `order_kernels` | Lemma 119.2, (119.18)–(119.21) | the same | Theorem 5.7; Notes `determinant` §§1–3, `schedule_bands` §4, `order_kernels` §3 |
| `occupied_ends` | §119, column after (119.17) | open ends | Note §§1–3; Lemma 5.2 |
| `occupied_repair`, `spin_repair` | §118.1, (118.3), (118.4), Lemma 118.2 | instruction field, cells | Theorem 11.1, Cor. 11.2, Prop. 11.3; covariance of ranks: `spin_repair` §§1–2; extension of frames and clipping: `repair` §§1–2 |
| `occupied_repair`, `antiperiodic_hierarchy` | §118.3 | list of trees closed under the lattice symmetries | Lemma 11.4 |
| `occupied_repair` | (119.7) | replica of a coarse field on the fine lattice | Note §2 |
| `occupied_rotation` | (118.8), (118.9), (119.22) | ordered evaluation, change of the filled state | Note §§1–4; Lemma 6.1 |
| `occupied_regions` | (119.22)–(119.23) | many slots and changes of the state together | Note §§1–4 (the note gives the estimate that lies between the two numbers); Lemma 6.4 |
| `occupied_startup` | (118.9)–(118.10), (119.4)–(119.5) | packing, evaluation, norms | §6.1, Def. 6.2, Lemma 6.5; matter part Note §3; both parts: `proofs/gauge/expansion.md`, Theorem 9.1 |
| `occupied_components`, `order_integration`, `occupied_inherited`, `spin_gaussian` | (119.4)–(119.5) | norms | Def. 6.2, Lemmas 6.3, 6.4 |
| `occupied_stationary` | Lemma 119.1, (119.2), (119.7)–(119.10) | stationary graph rows and scalar | Theorem 7.1 under (G1)–(G3) |
| `occupied_inherited`, `order_integration`, `occupied_cancellation` | (120.5) | two open slots with two zero moments | Lemma 9.1; `cancellation` §2 |
| `occupied_wave`, `order_normalization` | (120.1)–(120.7) | kinetic reading, wave factor | Lemmas 9.2–9.4, Prop. 9.5; hypotheses (9.5): `wave` §2 |
| `occupied_reset`, `order_normalization` | (120.1)–(120.8) | change of the coupling | Lemmas 9.6, 9.7, Prop. 9.8; indicators: `reset` §§2–3 |
| `occupied_screening` | (120.4) | trial range of the coupling | end of §9.3 |
| `occupied_screening` | §121 | sum of the matter increments | Lemmas 10.1, 10.2; (10.2): Note §§2–4, `schedule_stationary` §4 |
| `occupied_integrand` | §119 | interchange of particles and holes | Note §§1–3; Lemma 4.4 |
| `occupied_cancellation` | §119.2, (119.5) | projected symbol, norm | §9.2, Def. 6.2 |
| `schedule_step` | §§118–120 | all of the above on the schedule | Theorem 5.7 (any $j$, $L$), Def. 6.2, §9 |
| `schedule_derivatives` | §§118–120 | says that it is independent of them | nothing needed |

## 13. Open points

What is not proved in this file, with what is missing.

1. **Input (G2) of Theorem 7.1.** The bound of the cubic part of $S_{\mathrm{cl},s+1}$, uniform in the level, is assumed for $s+1<N$. The files `proofs/gauge/{predictor,linear-flow,expansion}.md` do not prove it. `expansion.md` has a related hypothesis (A), also not proved there. Its bound (3.2) contains a factor $p$ that may grow with the logarithm of the coupling, so (A) as stated does not imply (G2) with a constant $C_L$. What is missing is a bound of the third derivative of the classical action through the recursion of the minimizers, with constants that do not grow with the number of steps. Theorem 7.1, and everything that uses its rows for $s+1<N$, is conditional on this. (G1) and (G3) are proved in `predictor.md`, Lemma B1, and `linear-flow.md`, Theorems 1 and 2.
   The hypothesis $\lVert S_{\mathrm{cl},s}\rVert_{A'}\le C_jt^2$ of Proposition 9.8 is of the same kind. `expansion.md` assumes only the weaker bound $p\,t^2$ in (A).
2. **The interacting step.** Section 6 gives the definitions and the general sums. It does not prove that the clusters of the interacting integral satisfy the bounds that Theorem 6.6 and Proposition 6.7 assume. The notes `occupied_components` §§2–5, `spin_gaussian` §3 and `order_integration` §§2–5 treat these bounds, but they use the older manuscript also with numbers outside §§116–121: (7.4), §§10–16, in particular (10.19)–(10.30), Lemmas 10.5, 10.6, 10.8, (11.2)–(11.8), (12.4)–(12.14), Lemma 13.1 with (13.4)–(13.13), (14.1)–(14.3), (15.2), (15.7)–(15.10), Lemma 16.1 with (16.2)–(16.5). `proofs/gauge/expansion.md` replaces most of them (its §11 has a table), under its hypotheses (F), (A), (C), (E), (G). Of these, (F) is Theorem 1 of `fluctuation.md`, (E) is Theorem 5 of `rough.md`, and the low orders are in `loop.md`. (A) and (C) for lower levels follow from the local form of the classical action, which is assumed ((J′) of `rough.md`). For (G), item 1, our Theorem 5.7 gives the kernel bounds near slowly varying fields; we did not compare the two formulations line by line.
3. **Forward factorization.** Theorem 3.5 is exact, for insertions that are moved to the fine level. If a proof uses factorization after an integration step (insertion fixed at a fine level, density at a coarse level), only an exponentially small remainder is available: (6.4) under the hypothesis of Proposition 6.7, or `proofs/gauge/expansion.md`, Theorem 10.2, under the hypotheses there. Exact factorization fails in this direction (§10.3 there).
4. **Conditions (K1)–(K4).** They were read off from the description of the block in the article. If the definition of the block changes, for example if the auxiliary variables get a law that depends on the links, they must be checked again.
5. **Ends in a curved field.** (5.3) has polynomial weights. An exponential weight with a rate independent of $L$ in coarse units, as in (5.1), is proved for the free ends only.
6. **Free filter.** (F1)–(F3) are quoted from `schedule_bands` §§2–3 and the article. We checked the consequences (Lemmas 5.1, 5.2) numerically, see below, but not the uniformity of $\kappa_j$, $C_j$.
7. **Screening.** (10.2) is quoted from the notes. This file proves the exact relation (10.1) between two levels and the summation.
8. **Indicator functions** in the normalizations of §9 (terms that move to the exceptional array) and the hypotheses (9.5) are proved in the notes cited there, not here. Their proofs use item 2.
9. **Change of the filled state** near rough fields, with the count of regions, is proved in `rotation` and `regions`. We only supplied the algebra (Lemma 6.1) and the slot count (Lemma 6.4). A second proof of the change of state, from the kernel bounds, is in `proofs/gauge/expansion.md`, Lemma 5.2.

**Numerical checks.** We checked with exact matrices on a Fock space with 8 fine and 4 coarse modes: Proposition 1.3 for all words, with $\nu\in\{-4,-2,0,2,4\}$; Proposition 2.1(a), (b), (e); Theorem 4.2(a)–(c) with a random graph $G$ and three slots; Lemma 4.4. All errors were below $10^{-13}$. The norm of the free inverse in Lemma 5.1, divided by $L$, was between $0.40$ and $0.70$ for $L=3,5$, $m=3$ at four momenta including $p=0$ (bare Wilson projection at the fine level). Claims 1 and 2 in the proof of Theorem 11.1 were checked for all words up to length 6, respectively 3+3, and the independence for a cycle of length 7. These checks do not replace any proof.
