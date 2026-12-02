# A universal small-fundamental-plaquette region with positive original Wilson Pfaffian

Research derivation by GPT-6 Astra Pro `november_relative_bridge`, for Li Botao's Wilson–Majorana B08/C14 work. Base: main `496b64b7c802cf87e13431a8b22630ea45a352a2`; comparison with November transfer PR 268 at `30ef9cafee079b2ccc0cee05feab63dc65b0faeb`. This note changes no physical action, source, mass normalization, spin structure, or score. Independent review is still required.

## Statement and exact limitation

There is a number \(0<\rho_0\le 1/240\), independent of the integer \(N\ge36\), such that the **original oriented adjoint Wilson–Majorana Pfaffian at \(m=-1/2\) is strictly positive** on every periodic fundamental \(SU(2)\) link field satisfying

\[
\max_p\|I-U_p\|\le\rho_0.
\tag{1}
\]

The original antiperiodic temporal spin seam is retained. All topological components satisfying (1) are included. The proof does not deform their fields to the trivial field. It proves the existence of one universal threshold; it does **not** identify that threshold with \(1/240\). The latter number supplies an explicit invertibility region only.

For each fixed \(0<d_0\le1/2\), the same positivity holds simultaneously for

\[
d_0\le -m\le 2-d_0,
\qquad
\max_p\|I-U_p\|
\le\min\{\rho_0,d_0/120\}.
\tag{2}
\]

Neither statement controls the integral over the complementary gauge fields. In particular, neither is a proof that the full gauge-integrated signed Ward numerator is negative.

## Source inputs actually used

1. **November Wilson gap.** `yang-mills-group/OpenAI-chiral-20261115`, commit `986dd35e0c0c930b90b0cd5886fb066ff7126be0`, `YM/CF/Operator/Gap.lean`, `WilsonFrame.gap`, lines 199–220, blob `db71bd3e8cf38dc64154e75552717e434acbc64d`. Its original thermal-adjoint specialization is proved in the sibling `criterion_frontier/heavy_admissible_supplier.md`. With fundamental chord at most \(\rho\), the represented commutators have norm at most \(2\rho\), and

   \[
   D_W(-1)^\dagger D_W(-1)\succeq(1-60\rho)I.
   \tag{3}
   \]

2. **The universal Wilson matrix represents the Bott class.** Y. Kubota, *The index theorem of lattice Wilson–Dirac operators via higher index theory*, [arXiv:2009.03570v1](https://arxiv.org/pdf/2009.03570v1), Proposition 3.7 and Theorem 3.14, pp. 9–12. Theorem 3.14 concerns a sequence of almost commuting unitary tuples, allows their dimensions to grow, and identifies its Wilson half-signatures in \(\prod\mathbb Z/\bigoplus\mathbb Z\). It is not restricted to a fixed smooth connection.

3. **The almost-flat bundle index pairing.** B. Hanke and T. Schick, *Enlargeability and index theory*, [arXiv:math/0403257v4](https://arxiv.org/pdf/math/0403257v4), Section 2, Theorem 2.1, Proposition 3.4, Proposition 3.5 and Theorem 3.7. The arXiv version numbers the last result 3.7; Kubota cites the published numbering 3.8. The hypotheses allow arbitrary ranks and different bundle classes, and require that curvature norms tend to zero on a single fixed compact base. The result identifies the index of the quotient flat bundle with the sequence of the finite-dimensional bundle indices modulo finitely supported sequences. Kubota's Lemma 4.2, pp. 13–14, displays the resulting pairing calculation on the torus.

4. **Original Pfaffian orientation.** The exact Kramers-pair sign argument in `n1/research/october_ym_majorana_20261124/wilson/mass_root/negative_flux_pfaffian.md`, commit `5884e998493c44981587568f31c21cfe000da252`, is applied to the same original Hermitian Wilson matrix. The relevant argument is repeated below rather than inferred from a Dirac determinant.

The new supplier is the uniform interpolation and its use in the almost-flat sequence argument. A fixed-connection continuum-limit theorem by itself does not prove (1).

## 1. An interpolation with a volume-independent curvature bound

Work first on the smooth torus \(\mathbb R^4/N\mathbb Z^4\) with lattice spacing one. Triangulate each unit cube by its 24 ordered-coordinate simplices. A simplex has the five vertices

\[
x,\quad x+e_{\pi(1)},\quad
x+e_{\pi(1)}+e_{\pi(2)},\quad
x+e_{\pi(1)}+e_{\pi(2)}+e_{\pi(3)},\quad
x+e_1+e_2+e_3+e_4.
\tag{4}
\]

The triangulation is periodic and has a fixed finite list of local shapes. Since \(N\ge36\), each such local shape is embedded across the periodic seams without identifying distinct vertices of one simplex.

For vertices \(v,w\) joined by an edge of this triangulation, define \(g_{vw}\) as the product of the fundamental lattice links along the increasing-coordinate path from \(v\) to \(w\) when \(v\le w\) in its local cube. This matrix maps the fiber at \(w\) to the fiber at \(v\), as in the convention \((T_\mu f)(x)=\operatorname{Ad}U_\mu(x)f(x+e_\mu)\). Set \(g_{wv}=g_{vw}^{\dagger}\) and \(g_{vv}=I\). Original axis edges keep their original link matrices exactly.

For three vertices in one simplex, put them in their chain order. The two successive coordinate increments are disjoint sets of total cardinality at most four. Changing the concatenated increasing-coordinate paths to the one increasing-coordinate path requires at most

\[
|A||B|\le4
\]

adjacent interchanges of different coordinate steps. Every interchange replaces two paths around one original fundamental plaquette. Unitary telescoping therefore gives

\[
\|g_{vu}g_{uw}-g_{vw}\|\le4\rho
\tag{5}
\]

for every ordering of the three vertices. Changing the ordering only multiplies the triangle holonomy or its inverse by unitary matrices.

Choose once on the infinite periodic triangulation smooth nonnegative functions \(w_v\), supported in the open vertex stars, with

\[
\sum_v w_v(x)^2=1.
\tag{6}
\]

This choice can be made by translating one compactly supported bump function and normalizing the square sum. To check the uniformity, the function \(\max_v\operatorname{dist}(x,\operatorname{star}(v)^c)\) has a strictly positive minimum on a unit fundamental cube. Smaller closed vertex stars still cover; choose the bump to equal one there and have support inside the original open star. All derivatives of the resulting functions have bounds depending on this one choice only. Periodize the same functions on each \(N\)-torus. At any point, the vertices with nonzero functions lie in its minimal simplex, so there are at most five. At a vertex only its own function is nonzero. On the interior of a triangulation edge only its two endpoint functions can be nonzero.

Let \(D\) denote the fixed bound

\[
D=\sup_{x,\,|\xi|=1}
\left(\sum_v|\partial_\xi w_v(x)|^2\right)^{1/2}<\infty.
\tag{7}
\]

This is a bound on auxiliary interpolation functions, not a normalization of any physical lattice variable.

On the trivial bundle with fiber \(\bigoplus_v\mathbb C^2\), form the smooth Hermitian matrix

\[
P_{vw}(x)=w_v(x)g_{vw}w_w(x).
\tag{8}
\]

For nonadjacent vertices one may put any fixed unitary inverse pair in (8), because the corresponding product of functions vanishes identically. On the open star of a vertex \(a\), define an isometry

\[
(S_a(x)z)_v=w_v(x)g_{va}z,
\qquad S_a^\dagger S_a=I_2.
\tag{9}
\]

All vertices with nonzero functions there share a simplex with \(a\). Equation (5) and Cauchy–Schwarz give the operator estimates

\[
\|P-S_aS_a^\dagger\|\le4\rho,
\qquad
\|\partial_\xi P-\partial_\xi(S_aS_a^\dagger)\|
\le8D\rho,
\tag{10}
\]

for every unit \(\xi\). For example, if \(\Delta_{vw}=g_{vw}-g_{va}g_{aw}\), then

\[
\begin{aligned}
\left|\sum_{v,w}z_v^\dagger w_v\Delta_{vw}w_w z_w\right|
&\le4\rho\left(\sum_v w_v|z_v|\right)^2\\
&\le4\rho\sum_v|z_v|^2.
\end{aligned}
\tag{11}
\]

Differentiating the two weights gives the second estimate in (10), with the same calculation applied to \(\partial_\xi w\) and \(w\). Also

\[
\|\partial_\xi(S_aS_a^\dagger)\|\le2D,
\qquad S_a^\dagger dS_a=
\sum_vw_v\,dw_v\,I_2=0.
\tag{12}
\]

For \(\rho\le1/240\), the matrix \(P\) has exactly two eigenvalues in the interval \([1-4\rho,1+4\rho]\) and all its other eigenvalues in \([-4\rho,4\rho]\). Its spectral projection \(Q\) for the first interval is smooth, has complex rank two, and has the contour formula

\[
Q=\frac1{2\pi i}\int_{|z-1|=1/2}(z-P)^{-1}\,dz.
\tag{13}
\]

Each fundamental \(SU(2)\) matrix commutes with the standard quaternionic antilinear map on \(\mathbb C^2\). Consequently \(P\), \(Q\) and the connection \(Qd\) preserve that map. The image of \(Q\) is therefore a smooth quaternionic line bundle, equivalently a rank-two Hermitian bundle with structure group \(SU(2)\). Denote it by \(E\).

Here are explicit bounds sufficient for the argument. Put \(\delta=4\rho\le1/60\) only within this calculation. The two resolvents in (13), for \(P\) and \(S_aS_a^\dagger\), have norms at most 4 and 2. The contour has length \(\pi\). The resolvent identity and its derivative give

\[
\begin{aligned}
\|Q-S_aS_a^\dagger\|&\le4\delta,\\
\|\partial_\xi Q-\partial_\xi(S_aS_a^\dagger)\|
&\le\tfrac12(32+64+32)D\delta=64D\delta,\\
\|\partial_\xi Q\|&\le(2+64\delta)D\le\tfrac{46}{15}D<4D.
\end{aligned}
\tag{14}
\]

For the derivative calculation, write \(R-R_0=R(P-S_aS_a^\dagger)R_0\), and expand

\[
R(\partial P)R-R_0\partial(S_aS_a^\dagger)R_0
=R\partial(P-S_aS_a^\dagger)R
 +(R-R_0)\partial(S_aS_a^\dagger)R
 +R_0\partial(S_aS_a^\dagger)(R-R_0).
\tag{15}
\]

The flat local projection \(S_aS_a^\dagger\) has zero induced curvature by (12). Expanding \(Q[\partial_\xi Q,\partial_\zeta Q]Q\) around it, for unit \(\xi,\zeta\), bounds the curvature of \(Qd\) by

\[
\begin{aligned}
&4\delta\,2(4D)^2
+2(64D\delta)(4D)
+2(2D)(64D\delta)
+2(2D)^2(4\delta)\\
&\hspace{15mm}=928D^2\delta
\le4096D^2\rho.
\end{aligned}
\tag{16}
\]

Higher derivatives are uniformly bounded as well: every derivative of \(P-S_aS_a^\dagger\) differentiates only fixed weights and still contains a triangle error bounded by \(4\rho\); differentiation of the fixed contour formula uses resolvents with the uniform bounds above. Thus this construction also supplies the uniform local regularity needed when assembling a sequence of bundles.

More precisely, the local orthonormal frame

\[
Q S_a(S_a^\dagger Q S_a)^{-1/2}
\]

differs from \(S_a\) by \(O(\rho)\) in each fixed \(C^k\) norm. This follows by differentiating (13) and the positive inverse square root; its argument has lower bound \((1-4\delta)I\succeq(14/15)I\). Its connection form for the **original connection \(Qd\)** has \(C^k\) norm at most \(C_k\rho\), since \(S_a^\dagger dS_a=0\). The constants \(C_k\) depend only on the fixed interpolation functions and derivative order, not on the field, the vertex, or \(N\). In particular all covariant curvature derivatives have this same uniform form of bound.

**Exact edge transport.** On an original axis edge \([v,w]\), (8) equals \(S_vS_v^\dagger\) exactly, since only the two endpoint functions occur. Thus \(Q=S_vS_v^\dagger\) on the edge and \(S_v^\dagger\partial_{[v,w]}S_v=0\). Its endpoint frames are the canonical frame at \(v\) and the canonical frame at \(w\) multiplied by \(g_{wv}\). The parallel transport from \(w\) to \(v\) is exactly \(g_{vw}=U_\mu(v)\), including all periodic edges. No limiting replacement of the original link field has occurred.

## 2. One fixed base with all growing volumes retained

Take a sequence of arbitrary admissible fields, with sizes \(N_j\ge36\) and maximum fundamental chord \(\rho_j\to0\). Neither the sizes nor the bundle classes are required to be equal. Apply Section 1 separately to obtain \(SU(2)\) bundles \(E_j\) on \(\mathbb R^4/N_j\mathbb Z^4\).

Take their complex adjoint bundles and tensor with the flat line having temporal holonomy \(-1\) and spatial holonomies \(+1\). This implements the prescribed spin seam. It has no curvature. In \(\mathfrak{su}(2)\), a fundamental eigenvalue pair \(\pm i\alpha\) becomes the adjoint eigenvalues \(0,\pm2i\alpha\), so the adjoint curvature norm is at most twice the fundamental one.

Push these bundles forward along the local isometry

\[
\mathbb R^4/N_j\mathbb Z^4\longrightarrow
\mathbb R^4/\mathbb Z^4.
\tag{17}
\]

The fiber of the resulting bundle is the direct sum over the \(N_j^4\) sheets. It has complex rank \(3N_j^4\), and its curvature is block diagonal. Equation (16) yields

\[
\|F_j\|\le8192D^2\rho_j\longrightarrow0.
\tag{18}
\]

The base torus in (17) is the same fixed unit torus for every \(j\); the construction changes no lattice lengths or physical normalization. Its unit negative-coordinate loops permute the sheets and perform exactly the original adjoint one-step transports. By the exact edge calculation, their monodromy operators are precisely the original \(T_{j,\mu}\), including the antiperiodic sign at the temporal seam.

Smooth spinor sections on the covering torus are the same sections as spinors with values in this direct-image bundle on the base. The covering is a local isometry, and the Dirac operators agree under this identification. Their kernels and graded kernel dimensions therefore agree exactly.

The index on the covering torus is divisible by four. This assertion uses the existence of the **fundamental** \(SU(2)\) bundle constructed above. For completeness, the formal roots of its rank-two complex bundle are \(x,-x\), and the complex adjoint roots are \(2x,0,-2x\). The degree-four Chern-character terms are

\[
\begin{aligned}
[e^x+e^{-x}]_{\deg4}
&=\frac{x^2}{2}+\frac{x^2}{2}=x^2,\\
[e^{2x}+1+e^{-2x}]_{\deg4}
&=\frac{4x^2}{2}+\frac{4x^2}{2}=4x^2.
\end{aligned}
\tag{19}
\]

The tangent bundle of the torus is trivial and the temporal flat line has Chern character one. The ordinary Dirac index formula consequently gives

\[
\operatorname{Index}D_{\operatorname{ad}E_j\otimes L_-}
=4\operatorname{Index}D_{E_j}\in4\mathbb Z.
\tag{20}
\]

Any simultaneous reversal of the chirality convention reverses both indices and preserves (20).

## 3. The quotient index pairing gives eventual divisibility at the original cutoff

The covariant shifts have

\[
\|[T_{j,\mu},T_{j,\nu}]\|\le2\rho_j\longrightarrow0.
\tag{21}
\]

Embed the finite matrix algebras as corners of the compact operators. The classes of the bounded shift sequences commute in the quotient by norm-zero sequences, and hence give a representation of \(C^*(\mathbb Z^4)\) in the corresponding quotient corner. This is precisely the almost-monodromy representation of the bundles in Section 2: their generator holonomies are the actual shifts, not just nearby matrices.

The quotient bundle and its monodromy must be compared using the original connections. Hanke–Schick Theorem 2.1 permits a change of the block connections in assembling a smooth bundle; the following direct construction avoids that change.

Fix a finite good cover by convex coordinate balls of the unit base torus. In each bundle of Section 2, choose an orthonormal frame at each ball's center and extend it by radial parallel transport for its original connection. Section 1's covariant curvature bounds pass to the adjoint bundle and to the direct image without any factor of \(N_j^4\), since every relevant operator is block diagonal. In radial gauge the connection form satisfies the usual exact radial integral identity

\[
(A_j)_i(x)=\int_0^1 t\,x^k(F_j)_{ki}(tx)\,dt.
\]

The fixed ball radii and the covariant curvature-derivative bounds imply \(\|A_j\|_{C^k}\le C_k\rho_j\) for each fixed \(k\). For the derivative implication, use \(\partial F_j=\nabla F_j-[A_j,F_j]\) and induction in this identity and the radial integral. Every term contains either a covariant curvature derivative or a lower-order connection factor, so the constants remain uniform. On an overlap the unitary transition matrix satisfies

\[
dG_j=G_j A_{j,\mathrm{second}}-A_{j,\mathrm{first}}G_j.
\]

It has norm one, and this identity and induction give \(\|d^kG_j\|\le C_k\rho_j\) for every positive \(k\). Their zeroth-order values need not converge.

Embed each fiber as a fixed finite-rank corner of the compact operators and take bounded sequences of these corners. The sequences of transition matrices and of connection forms are norm-smooth: the uniform bound on derivatives of order \(k+1\) gives a uniform Taylor remainder for derivatives of order \(k\). The componentwise exact cocycle identities therefore assemble a smooth Hilbert-module bundle, and the componentwise original connection forms assemble its connection. No block connection is modified. After quotienting by norm-zero sequences, the local connection forms vanish and the transition functions are locally constant, because all their positive-order derivative sequences tend to zero.

The quotient map commutes with parallel transport on each fixed path. Indeed parallel transport is the norm-convergent Picard solution of its linear connection ODE on each of finitely many cover segments, followed by a finite product of overlap transitions. A bounded algebra homomorphism commutes with all these sums, limits, and products. Choose the basepoint corner identifications to be the original ordered lattice-site/color fibers. The quotient holonomy on each unit negative-coordinate loop is then **exactly** the class of the sequence \((T_{j,\mu})_j\). Thus the flat quotient bundle is the one associated to \(\pi^\flat\), with the original seam retained.

Hanke–Schick's componentwise index-pairing argument now applies to this directly assembled bundle. Naturality of the index pairing and the fact that the higher torus Dirac index is the Bott element give, in the identification of Proposition 3.5,

\[
\pi^\flat_*(\beta)
=\bigl(\operatorname{Index}D_{\operatorname{ad}E_j\otimes L_-}\bigr)^\flat
\quad\hbox{in}\quad
\prod_j\mathbb Z\big/\bigoplus_j\mathbb Z.
\tag{22}
\]

The rank term in the virtual-bundle formulation is zero because the untwisted torus Dirac index is zero. No assumption that the finite bundle indices or ranks are fixed is used. The componentwise proof is the same pairing calculation displayed in Kubota's Lemma 4.2, with the separate finite indices retained instead of replacing them by the index of one fixed connection.

For the Wilson matrix, write

\[
H_j=\gamma_5D_W(-1/2).
\]

With the skew-adjoint Clifford matrices \(c_\mu=-\gamma_5\gamma_\mu\), Kubota's hermitian Wilson polynomial at cutoff mass \(1/2\) is

\[
\begin{aligned}
\sum_\mu c_\mu\frac{T_{j,\mu}-T_{j,\mu}^\dagger}{2}
+\gamma_5\left[\sum_\mu\left(\frac{T_{j,\mu}+T_{j,\mu}^\dagger}{2}-1\right)+\frac12\right]
&=-H_j.
\end{aligned}
\tag{23}
\]

Use the same Clifford grading in the continuum index pairing. The November gap (3) gives, for every sufficiently large \(j\),

\[
\sigma_{\min}D_W(-1/2)
\ge\sqrt{1-60\rho_j}-\frac12
\ge\frac{\sqrt3-1}{2}>\frac14.
\tag{24}
\]

Thus Theorem 3.14 applies directly to (23). If \(I(-H_j)\) is the half-signature, namely the number of positive eigenvalues of \(-H_j\) minus half its dimension, it gives

\[
\bigl(I(-H_j)\bigr)^\flat=\pi^\flat_*(\beta).
\tag{25}
\]

Equations (22) and (25) say that the integer sequence

\[
I(-H_j)-\operatorname{Index}D_{\operatorname{ad}E_j\otimes L_-}
\]

has finite support. Therefore

\[
I(-H_j)\in4\mathbb Z
\quad\hbox{for all sufficiently large }j.
\tag{26}
\]

This conclusion is an equality of integers at the original finite lattice sizes. It does not exchange the volume limit with a fixed-field continuum limit.

## 4. A universal threshold and the original Pfaffian sign

If no universal \(\rho_0\) in (1) existed, for every positive integer \(j\) one could choose a lattice size \(N_j\ge36\) and a field with

\[
\max_p\|I-U_p\|\le\min\{1/240,1/j\}
\]

whose Wilson half-signature at \(m=-1/2\) was not divisible by four. Such a sequence contradicts (26). Hence one universal threshold exists and can be decreased to at most \(1/240\).

The real adjoint thermal shifts have the original quaternionic spin symmetry. The antiunitary operator made from complex conjugation and the product of the two imaginary Euclidean gamma matrices squares to \(-I\) and commutes with \(H_m=\gamma_5D_W(m)\). Every eigenvalue of \(H_m\) therefore has even multiplicity. At positive mass, accretivity and continuation to arbitrarily large positive mass give exactly \(6N^4\) negative eigenvalues and the original positive Pfaffian orientation.

Along a real mass path, a crossing of one Kramers doublet changes the sign of the original Pfaffian once. An even-order tangency changes neither sign. This follows by taking local real-analytic eigenbranches of the finite Hermitian pencil: the product of one member of each doublet is a real-analytic square root of the determinant, and the original orientation fixes its sign at the positive-mass anchor. If \(n_-(H_m)\) denotes the negative-eigenvalue count, this proves

\[
\operatorname{sgn}p_m
=(-1)^{(n_-(H_m)-6N^4)/2}
=(-1)^{I(H_m)/2}.
\tag{27}
\]

By (26) and the universal-threshold argument, \(I(H_{-1/2})=-I(-H_{-1/2})\) is divisible by four. Equations (24) and (27) prove strict positivity.

For (2), write \(d=-m\). If \(d_0\le d\le2-d_0\) and \(\rho\le d_0/120\), then

\[
\begin{aligned}
\sigma_{\min}D_W(-d)
&\ge\sqrt{1-60\rho}-|1-d|\\
&\ge1-60\rho-(1-d_0)\\
&=d_0-60\rho\ge d_0/2>0.
\end{aligned}
\tag{28}
\]

The complete interval includes \(d=1/2\). The original Pfaffian has no zero on it and keeps the positive sign just proved. This proves (2).

## What this supplies, and what remains

The construction gives an actual fundamental-lift argument for every sufficiently small admissible component, including nonzero topological charge. It proves more than Kramers degeneracy: the latter only forces the Wilson half-signature to be even. It is compatible with the prior negative-flux example, whose fundamental links contain center plaquettes and therefore cannot enter (1), although its adjoint curvature can be arbitrarily small.

The argument is nonquantitative only at the final almost-flat index comparison. It therefore leaves the numeric assertion \(\rho_0=1/240\) unproved. It also leaves the signed, source-weighted contribution of the complement of (1) unbounded. The existing absolute-pressure estimate and active-site tail do not provide that cancellation estimate. No B08.3.3 credit is requested.

## Exact local replay

`python check_uniform_small_fundamental_phase.py` passes 299 exact checks, recorded in `uniform_small_fundamental_phase_checks.json`. They include all 240 ordered-simplex triangles, all six reorderings of a triangle holonomy, noncommuting rational \(SU(2)\) frame identities, vanishing flat-projection curvature, quaternionic symmetry, the original Wilson coefficient conversion, Kramers identities, and the rational constants in (14)–(18). These finite checks do not evaluate the quotient index pairing, determine \(\rho_0\), or certify an integrated Ward sign.
