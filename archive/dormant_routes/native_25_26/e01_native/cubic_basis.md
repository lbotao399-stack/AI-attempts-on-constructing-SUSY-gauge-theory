# The cubic-gluino channel of the original coordinate group

Task [Issue 23](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/23), native-original E01, with its unchanged map-1.0.0 criterion. Main input: [e8387786d2f736d44f940021a288f96c44c7aaa2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e8387786d2f736d44f940021a288f96c44c7aaa2). Criterion pin: [a25ea6491ecb34f4d2ba52b31e75d47cc308b63a](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a25ea6491ecb34f4d2ba52b31e75d47cc308b63a/n1/milestones/catalog.md#e01).

Human operator: 李博滔. Calculation and proof: ChatGPT / GPT-6 Astra Pro, cubic-sector instance. Independent review is attributed separately in the packet review; it is AI review, not external human refereeing.

**Conclusion.** For the original based-plaquette action's ordinary coordinate-permutation group, the complete local three-gluino space with the axial character of the supercurrent divergence has complex dimension one. In the existing notation its nonzero generator is

$$
\boxed{\displaystyle
\operatorname{tr}\!\left[
  (\lambda^T C\gamma(n)\lambda)\,\gamma(n)\lambda
\right],\qquad n=(1,1,1,1).}                            \tag{1}
$$

No normalization of $n$, $\lambda$, the color trace or the source is changed. This channel is absent in the stronger four-corner classification. It must be retained in the original-action basis and in its full nonlinear gauge equation.

## 1. Conventions and all three physical gluinos

Use exactly $S,\lambda,C,\gamma_\mu,\gamma_5,n$ and the axial law from [supercurrent_channels.md, §§1–3,6](../../../supercurrent_channels.md). Here $S$ is the four-component complex Dirac spin representation used for the single adjoint Majorana field, and $n$ is the existing invariant coordinate vector. The color generators are $T_a=-\mathrm i\sigma_a/2$, so

$$
[T_a,T_b]=\epsilon_{abc}T_c,\qquad
T_aT_b=-\frac{\delta_{ab}}4I_2+\frac{\epsilon_{abc}}2T_c,
\qquad
\operatorname{tr}(T_aT_b)=-\frac{\delta_{ab}}2,
\qquad
\operatorname{tr}(T_aT_bT_c)=-\frac{\epsilon_{abc}}4.       \tag{2}
$$

The last identity follows by multiplying the displayed product by $T_c$ and taking its fundamental trace. Write $\lambda=\lambda^aT_a$ in these original Pauli components. Inside the color traces in this note, the displayed transpose acts on the spin indices; the color matrices multiply in their written order. Formula (7) makes every component explicit. Every spin and color component is retained.

There is one invariant trilinear tensor for three adjoints, namely $\epsilon_{abc}$: the adjoint is spin one, and the spin-one summand in $1\otimes1=0\oplus1\oplus2$ occurs once and is antisymmetric. Equivalently (2) supplies this unique fundamental trace. Exchanging the first two spin slots in

$$
\epsilon_{abc}\lambda_\alpha^a\lambda_\beta^b\lambda_\gamma^c
$$

exchanges the two color labels, giving one minus sign, and the two Grassmann fields, giving a second minus sign. The expression is symmetric in $\alpha,\beta,\gamma$. Consequently the complete cubic classification is precisely the space of intertwiners

$$
\operatorname{Hom}\big(\operatorname{Sym}^3 S,S\big)       \tag{3}
$$

for the actual coordinate lifts, with the required axial character imposed. This use of the symmetric cube does not replace the physical Grassmann fields by commuting fields. Commuting variables below only encode the symmetric spin tensor.

## 2. Ordinary permutations, their lifts and the exact dimension

The original gauge action preserves the full ordinary permutation group $S_4$, and its fermions carry the charge-compatible lifts described in [supercurrent_channels.md, §6](../../../supercurrent_channels.md#6-two-relevant-spinors-on-the-original-action-and-their-consistency-test). Its proper subgroup is $A_4$. The action does not have the extra signed-coordinate reversals of the four-corner regulator; [plaquette_rotations.md, §§1,3](../../../plaquette_rotations.md) gives nonzero action defects.

For the adjacent coordinate transposition $(j,j+1)$ the lift is

$$
\frac{\mathrm i}{\sqrt2}\gamma_5(\gamma_j-\gamma_{j+1}),
\qquad j=1,2,3.                                       \tag{4}
$$

Its square is $I$, it preserves $C$ by transpose congruence, and its conjugation interchanges $\gamma_j,\gamma_{j+1}$ and fixes the other two gamma matrices. Adjacent lifts obey the braid relation; disjoint lifts anticommute. Thus they act through a double cover of $S_4$. The central element $-I$ acts as $-I$ both on $S$ and on $\operatorname{Sym}^3S$, so its two signs cancel in the intertwiner action. The dimension of (3) can therefore be computed by averaging one lift per ordinary permutation.

For a lift with spinor character $\chi$, the symmetric-cube character is

$$
\frac{\chi^3+3\chi\,\operatorname{tr}(U^2)
                  +2\operatorname{tr}(U^3)}6.
$$

Here $U$ only denotes the spin lift in this character calculation, and the powers are powers of the **same lift**. Expanding the products of three eigenvalues proves the formula: triples of distinct indices occur six times, triples with exactly two equal indices three times, and triples with all indices equal once.

The identity contributes $4\cdot20=80$. Odd permutations have an odd Clifford lift and hence zero spinor trace. A double transposition has rotation angle $\pi$ in the fixed-vector complement and also has spinor trace zero. For a three-cycle choose a lift with

$$
\operatorname{tr}U=-2,\qquad
\operatorname{tr}(U^2)=-2,\qquad
\operatorname{tr}(U^3)=4.
$$

Its symmetric-cube trace is $(-8+12+8)/6=2$, so its character product is $-4$. Changing the lift's sign changes both odd-degree characters and leaves their product fixed.

| Permutation type | Number | $\overline{\chi}\,\chi_{\operatorname{Sym}^3 S}$ |
|---|---:|---:|
| Identity | 1 | 80 |
| One transposition | 6 | 0 |
| Two disjoint transpositions | 3 | 0 |
| Three-cycle | 8 | $-4$ |
| Four-cycle | 6 | 0 |

Therefore

$$
\dim\operatorname{Hom}_{S_4}(\operatorname{Sym}^3S,S)
 =\frac{80+8(-4)}{24}=2.                               \tag{5}
$$

Using only $A_4$ would instead give four and would fail to impose the actual odd permutations.

## 3. Both intertwiners and the axial projection

The two coordinate-equivariant cubic spinors are

$$
\operatorname{tr}\big[(\lambda^TC\gamma(n)\lambda)\lambda\big],
\qquad
\operatorname{tr}\big[(\lambda^TC\gamma(n)\lambda)
                         \gamma(n)\lambda\big].        \tag{6}
$$

Every lift fixes $\gamma(n)$ by conjugation and preserves $C$. Also

$$
(C\gamma(n))^T=C\gamma(n).
$$

For a commuting spinor column $x$, the corresponding two symmetric spin maps are

$$
(x^TC\gamma(n)x)x,\qquad
(x^TC\gamma(n)x)\gamma(n)x .
$$

They are nonzero and independent. Indeed their linear dependence would imply that a scalar combination of $I$ and $\gamma(n)$ annihilates every $x$, because $x^TC\gamma(n)x$ is a nonzero polynomial. But $\gamma(n)$ is not scalar: $\operatorname{tr}\gamma(n)=0$ and $\gamma(n)^2=4I$. Their independence and (5) prove completeness before the axial condition.

The exact source symmetry is $\lambda\mapsto\mathrm i\gamma_5\lambda$, including every source-saturated sector. Its action on the bilinear is

$$
\begin{aligned}
(\mathrm i\gamma_5\lambda)^T C\gamma(n)
       (\mathrm i\gamma_5\lambda)
 &=-\lambda^T\gamma_5^T C\gamma(n)\gamma_5\lambda\\
 &=-\lambda^T C\gamma_5\gamma(n)\gamma_5\lambda\\
 &=\lambda^T C\gamma(n)\lambda .
\end{aligned}
$$

The first spinor in (6) consequently has character $+\mathrm i\gamma_5$. The second has character $-\mathrm i\gamma_5$ because $\{\gamma(n),\gamma_5\}=0$. Only the second has the supercurrent-divergence character. Both are Grassmann odd; fermion parity supplies no further projection.

In component form the complete allowed tensor, with the unchanged fundamental trace, is

$$
\boxed{\displaystyle
-\frac14
\sum_{\substack{a,b,c=1,2,3\\ \alpha,\beta,\gamma=1,\ldots,4}}
\epsilon_{abc}
(C\gamma(n))_{\alpha\beta}\gamma(n)_{\rho\gamma}
\lambda_\alpha^a\lambda_\beta^b\lambda_\gamma^c,
\qquad \rho=1,\ldots,4.}                               \tag{7}
$$

Its effective symmetric spin tensor is obtained by adding the three terms with $(\alpha,\beta,\gamma)$ cycled and dividing their displayed sum by three; this is a tensor identity, not a rescaling of (7).

## 4. A nonzero physical Grassmann coefficient and the Fierz distinction

Use the same exact spin basis as the existing replay:

$$
\gamma_j=\sigma_2\otimes\sigma_j\quad(j=1,2,3),\qquad
\gamma_4=\sigma_1\otimes I_2,\qquad
\gamma_5=\operatorname{diag}(1,1,-1,-1),\qquad
C=\gamma_2\gamma_4.
$$

Then

$$
\gamma(n)=
\begin{pmatrix}
0&0&1-\mathrm i&-1-\mathrm i\\
0&0&1-\mathrm i&1+\mathrm i\\
1+\mathrm i&1+\mathrm i&0&0\\
-1+\mathrm i&1-\mathrm i&0&0
\end{pmatrix},
\qquad
C\gamma(n)=
\begin{pmatrix}
0&0&-1+\mathrm i&-1-\mathrm i\\
0&0&1-\mathrm i&-1-\mathrm i\\
-1+\mathrm i&1-\mathrm i&0&0\\
-1-\mathrm i&-1-\mathrm i&0&0
\end{pmatrix}.
$$

In the ordered physical Grassmann monomial $\lambda^1_1\lambda^2_1\lambda^3_3$, the coefficient of (7) in output $\rho$ is

$$
-\frac12\left[
  (C\gamma(n))_{11}\gamma(n)_{\rho3}
 +2(C\gamma(n))_{13}\gamma(n)_{\rho1}\right]
=
\begin{pmatrix}0\\0\\2\\2\mathrm i\end{pmatrix}_\rho.     \tag{8}
$$

The factor $-1/2$ contains the trace factor $-1/4$ and the two orders of the symmetric bilinear. The remaining three placements of the last gluino are explicitly shown. Equation (8) proves that the channel is not an algebraic zero.

In contrast, the isotropic contraction obeys the exact Fierz identity

$$
\sum_{\nu=1}^4
\operatorname{tr}\big[
(\lambda^TC\gamma_\nu\lambda)\gamma_\nu\lambda
\big]=0.                                               \tag{9}
$$

The replay expands all twelve physical Grassmann variables and verifies every coefficient in (9), as well as the nonzero coefficients (8). Adding the **extra assumption** of covariance under a proper double-axis reversal, represented by $\gamma_1\gamma_2$, makes the unique axial-allowed tensor fail covariance. That transformation is not a symmetry of the original action. It must not be used to erase (7).

## 5. The full gauge equation has this cubic with its fixed coefficient

This section records the classical continuum equation used in the local operator quotient, in the existing physical field normalization. It does not replace the native finite-action force or remove its reconstruction and extra-action defects.

The continuum curvature term of [gauge_block.md, §3](../../../gauge_block.md#3-gauge-invariant-action) uses the Pauli metric and a once-per-plane two-form norm. With the gauge factor $1/g^2$ and the Majorana kinetic factor $1/2$, the two local action terms are

$$
\frac1{4g^2}\int F_{\mu\nu}^aF_{\mu\nu}^a\,\mathrm d^4x,
\qquad
\frac12\int
\lambda^{aT}C\gamma_\nu
\left(\partial_\nu\lambda^a+
 \epsilon_{abc}A_\nu^b\lambda^c\right)\mathrm d^4x.
$$

The derivative of the first term is

$$
\begin{aligned}
\frac1{2g^2}\int F_{\mu\nu}^a
 \left[(\nabla_\mu\delta A_\nu)^a
       -(\nabla_\nu\delta A_\mu)^a\right]\mathrm d^4x
 &=\frac1{g^2}\int F_{\mu\nu}^a
       (\nabla_\mu\delta A_\nu)^a\,\mathrm d^4x\\
 &=-\frac1{g^2}\int
       (\nabla^\mu F_{\mu\nu})^a\delta A_\nu^a\,\mathrm d^4x .
\end{aligned}
$$

The fermionic derivative is

$$
\frac12\int\epsilon_{adb}
 \lambda^{aT}C\gamma_\nu\lambda^b\,\delta A_\nu^d\,\mathrm d^4x
=-\frac12\int\epsilon_{dab}
 \lambda^{aT}C\gamma_\nu\lambda^b\,\delta A_\nu^d\,\mathrm d^4x.
$$

By (2) and the antisymmetry in the two color slots,

$$
\lambda^TC\gamma_\nu\lambda
=\frac12\epsilon_{abd}
  (\lambda^{aT}C\gamma_\nu\lambda^b)T_d.
$$

The full continuum gauge equation in these matrix conventions is consequently

$$
\nabla^\mu F_{\mu\nu}+g^2\lambda^TC\gamma_\nu\lambda=0.   \tag{10}
$$

The two independent $S_4$-equivariant contractions of a vector equation into an axial-odd spin matrix are the isotropic contraction and the contraction along $n$. Their complete equations are

$$
\begin{aligned}
&\sum_\nu\operatorname{tr}\!\left[
(\nabla^\mu F_{\mu\nu})\gamma_\nu\lambda\right]=0
&&\text{by (9)},\\
&\sum_\nu n_\nu\operatorname{tr}\!\left[
(\nabla^\mu F_{\mu\nu})\gamma(n)\lambda\right]
 +g^2\operatorname{tr}\!\left[
(\lambda^TC\gamma(n)\lambda)\gamma(n)\lambda\right]=0.
                                                               \tag{11}
\end{aligned}
$$

The plus sign and the coefficient $g^2$ are fixed by the displayed variations. In particular the second derivative channel and the cubic are one coupled equation-of-motion direction. Dropping either term changes the quotient. If the fermionic force is written as the Pauli components of $\delta S_f/\delta A_\nu$, its contraction with $\gamma(n)\lambda n_\nu$ equals **minus** (1); the exact Grassmann replay checks this ordering and sign separately.

## 6. Evidence and boundary of the result

Run from the declared worktree:

    python -I -B n1/research/team_20261124/e01_native/cubic_basis.py

The program constructs the coordinate lifts, verifies their charge transpose, braid and central-sign relations, evaluates every class character, and solves the full 80-column intertwiner system over exact Gaussian rational coefficients. Its ranks are 78 before the axial condition, 79 after it, and 80 after the forbidden extra double reversal. It also retains the fundamental trace factor, expands the complete physical Grassmann cubic, proves the isotropic Fierz zero by coefficient comparison and checks the nonlinear gauge-equation sign.

The written character proof supplies analytic completeness of this finite local cubic sector. Together with the separate derivative-sector and lower-dimension classification it supplies an input to the E01 acceptance review. The channel in (1) is a symmetry-allowed local mixing channel. Its appearance does not prove a quantum anomaly, and it is not a proof that its coefficient vanishes. Renormalized insertion expansions, contact theorems, the supersymmetry consistency problem and a continuum Ward limit remain separate obligations.
