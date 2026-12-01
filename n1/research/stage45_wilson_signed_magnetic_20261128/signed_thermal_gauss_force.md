# Exact signed Wilson temporal-link force sources from the physical Gauss law

Use the original periodic compact Wilson gauge theory with one adjoint Majorana field, antiperiodic fermion time, \(\beta=4/g^2\ge1\), and \(m\) in a fixed compact interval \(J\subset(-1,\infty)\). Spatial sides are at least two and \(N_t\ge2\). The Wilson action is \(S_W=\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)\), and the signed physical partition is \(Z_m\). Fix a temporal link \(h_x=U_0(t,x)\), oriented from the initial slice at \(t\) to the final one at \(t+1\) in the usual link gauge convention \(h_x\mapsto g_t(x)h_xg_{t+1}(x)^{-1}\). Let \(X_{h_x}^{a,L}\) differentiate \(h_x\mapsto e^{sT_a}h_x\) with \(T_a=-i\sigma_a/2\). Put \(G_x^a(t)=X_{h_x}^{a,L}S_W\). Its six plaquette terms form the spatial divergence of the original electric face vectors, rebased at the initial site. For a spatial spinor row \(r(x)\) define
\[
 \mathcal G_r(t)=\sum_{x,a}G_x^a(t)\,r(x)\lambda^a(t,x).
 \tag{1}
\]
Here \(\lambda\) is the complete original canonical Majorana field. The normalized signed coefficient of any ordered word of such sources on distinct slices and distinct marked temporal gaps is bounded by
\[
 \left|\left\langle\prod_{j}^{\mathrm{ordered}}\mathcal G_{r_j}(t_j)\right\rangle_m\right|
 \le\prod_j\frac{C_J}{\beta}\|r_j\|_{\ell^2}.
 \tag{2}
\]
Other gauge-invariant bounded slice sources can be included at different endpoint slices with their ordinary normalized slice operator norms. The statement holds as well for a mark based at the final endpoint, using the right variation defined below. It concerns the temporal-link gauge force, and hence the divergence of electric flux. A single direction of the electric field still needs a separate estimate.

## Exact temporal-link mark

In temporal gauge, write the gauge convolution kernel of one gap as
\[
 K(U,V)=\prod_{\ell=(z,y)} \exp\big[-\beta u(V_\ell U_\ell^{-1})\big],\qquad u(Q)=1-\operatorname{tr}Q/2.
\]
With temporal links \(h=(h_x)\) restored, the kernel is \(K(U,h\cdot V)\), where \((h\cdot V)_{zy}=h_zV_{zy}h_y^{-1}\). Let \(Y_x^a\) differentiate the infinitesimal spatial gauge rotation at \(x\) on one slice's gauge coordinate, keeping the Fock vector fixed. Since \(K\) is invariant under simultaneous identical gauge changes of both arguments,
\[
 X_{h_x}^{a,L}K(U,h\cdot V)=-(Y_x^a K)(U,h\cdot V).
\]
The Wilson derivative of the exponential on the left is \(-\beta G_x^a K\). After temporal gauge fixing on a marked gap, the exact resulting mark is therefore \(\beta^{-1}Y_x^a K\), with \(Y_x^a\) acting on the initial gauge coordinate of the kernel. The kernel commutes with \(Y_x^a\) as an operator. Each of the two plaquette occurrences in a spatial direction contributes the quaternion vector with coefficient \(+1/2\) when the varied temporal link is used forward, and \(-1/2\) for an inverse occurrence rebased at \(x\). Equivalently, at a fixed site \(x\), there is one outgoing and one opposite-oriented incoming spatial bond in each direction. This follows directly by differentiating the normalized trace of a plaquette word. The Lie algebra index in (1) is at the initial site because the temporal link is varied on its left.

For a final-endpoint force use \(X_{h_x}^{a,R,-}\) given by \(h_x\mapsto h_xe^{-sT_a}\). In the gauge-fixed kernel its derivative is \(+Y_x^a K\), so the force mark is \(-\beta^{-1}Y_x^a K\). Its index is at the final site and can there be contracted with \(\lambda^a(t+1,x)\). This sign convention is the one obtained by imposing reciprocal outward gauge rotations at both ends. For a direct use of this gauge-fixed formula one can put the seam on an unmarked gap. The pre-gauge argument below covers a marked seam too. The residual holonomy integral is in every case the physical projector of the [canonical thermal transfer][source]. The derivatives above concern the gauge kernel only.

## The local Fock replacement on the original physical space

Write \(F=F_m^{\mathrm{can}}\) for the canonical Fock density and \(D=vF\), where \(v=e^{-\beta S_{\rm sp}}\). The positive transfers \(T'=K^{1/2}D K^{1/2}\) and \(T=D^{1/2}KD^{1/2}\) act on the physical invariant Hilbert space. Use the convention \((\mathsf U(g)\Psi)(U)=\Gamma(\operatorname{Ad}g)\Psi(g^{-1}\cdot U)\), where the site rotations act in both canonical spin components. Define the finite-dimensional skew-adjoint Fock charge
\[
 Q_x^a=d\Gamma\bigl(\operatorname{ad}(T_a)\text{ on the canonical modes at }x\bigr).
\]
It is a sum of finitely many local creation-annihilation products. Its norm is bounded by the one-particle trace norm of the local generator, independently of the volume. For the physical gauge projector \(\Pi\), invariance says \(\Psi(g\cdot U)=\Gamma(\operatorname{Ad}g)\Psi(U)\), and hence
\[
 Y_x^a\Pi=Q_x^a\Pi,\qquad \Pi Y_x^a=\Pi Q_x^a.\tag{3}
\]
The first equality holds in the domain of the gauge-generator derivative, since the restriction of gauge-coordinate rotation to a physical vector is a differentiable finite-dimensional Fock rotation. The second follows as a form identity by skew-adjointness. The contraction of the two color vectors makes every complete mark below gauge invariant. Equation (3) does not assume that either colored factor separately preserves the physical space.

For the basic forward mark, the complete coherent slice density is \(B_x^a=vF[r(x)\lambda^a(x)]\), using the original graded source order. It sits before the marked outgoing gap. In the \(T'\) representation the inserted block, after summing the color index, is
\[
 \frac1\beta\sum_a K^{1/2} B_x^a K^{1/2}Y_x^a.
\]
On the physical space (3) replaces the rightmost derivative by \(Q_x^a\), which commutes with \(K^{1/2}\) because it acts only on the Fock factor. This yields a local normalized multiplication operator for use in the \(T\) representation:
\[
 \widehat{\mathcal G}^{\,L}_r(U)=
 \frac1\beta\sum_{x,a} F(U)^{-1/2}F[r(x)\lambda^a(x)](U)Q_x^a F(U)^{-1/2}.
 \tag{4}
\]
For the final-endpoint mark the gap sits before \(B_x^a\), and \(\Pi Y_x^a=\Pi Q_x^a\) places \(-Q_x^a\) on the left of the local coherent density. Thus its multiplication operator is \(-\beta^{-1}\sum_{x,a}F^{-1/2}Q_x^a F[r(x)\lambda^a(x)] F^{-1/2}\). No factor is commuted through \(F\). The compression and replacement can be done for each complete mark separately, since all other complete blocks preserve the physical space. A word with distinct endpoint slices has the exact ordinary transfer trace of these local insertions separated by powers of \(T\), with the original fermionic order. In particular the denominator remains \(Z_m\).


The same identities follow directly from Haar integration by parts before any gauge fixing, which also covers words marking the seam. For temporal \(h_x\), the derivative of \(e^{-\beta S_W}\) introduces \(-\beta G_x^a\), while the bare endpoint source is independent of \(h_x\). Moving the derivative onto the complete coherent fermion word changes only the overlap across the selected gap. In canonical normalization this overlap includes
\[
 \exp(\bar\psi_t R_h\psi_{t+1})
   =\langle\bar\psi_t|\Gamma(R_h)|\psi_{t+1}\rangle,
 \qquad R_h=\bigoplus_x\operatorname{Ad}(h_x)\otimes I_2 .
\]
At the thermal seam use the antiperiodic coherent argument, which leaves this derivative rule unchanged. A left derivative of \(\Gamma(R_h)\) is \(Q_x^a\Gamma(R_h)\), while the reciprocal right derivative is \(-\Gamma(R_h)Q_x^a\). Thus the force is immediately replaced by the local coherent density \(\beta^{-1}B_x^aQ_x^a\) at the initial endpoint or \(-\beta^{-1}Q_x^aB_x^a\) at the final endpoint. The remaining transporter is the original one and is treated by the same thermal projection. For distinct marked gaps the temporal-link derivatives do not differentiate the other force coefficients, because those depend on different temporal links. This proves the claim for any seam without changing the denominator or the ordered Grassmann polynomial.

## Spatial row norm and the signed coefficient estimate

In the exact [coherent map][source], write \(F[r(x)\lambda^a]=C_{x,a,-} F+F C_{x,a,+}\), where the two bare linear factors are in the annihilation and creation halves and their coefficient norms are bounded by \(C\|r(x)\|_2\). For example, the first term of (4) is a product of \(F^{-1/2}C_{x,a,-}F^{1/2}\) and \(F^{1/2}Q_x^a F^{-1/2}\). The second term and the two final-endpoint terms are products with analogous half-conjugations, preserving their stated order. Since \(Q_x^a\) is quadratic, every term is odd and of canonical degree at most three. Its linear factors have uniformly bounded exponentially localized coefficient rows by the [gapped half-conjugation bound][locality].

For a unit spinor row at \(x\), the corresponding odd multiplication coefficient without \(1/\beta\) can therefore be approximated in Fock norm by an odd operator on a radius-\(R\) neighborhood of \(x\), with error at most \(C_J e^{-c_J R}\) pointwise in the compact spatial links. For different sites, two such strictly disjoint localized odd coefficients anticommute, including against the adjoint. Truncating at less than half the distance shows their anticommutator has norm at most \(C_J e^{-c_J' d(x,y)}\). Schur summation on the cubic graph, with row weights \(\|r(x)\|_2\), yields
\[
 \|\widehat{\mathcal G}^{\,L}_r\|,\ \|\widehat{\mathcal G}^{\,R}_r\|
 \le \frac{C_J}{\beta}\|r\|_{\ell^2}.
\]
All bounds are uniform over the compact spatial gauge field. Applying Schatten Hölder to the exact normalized physical trace proves (2), without a gauge-volume factor or a modified partition. For a fixed physical spatial smear use \(r(x)=a^{3/2}f(x)\) in lattice spacing \(a\), so the squared row norm is precisely \(a^3\sum_x\|f(x)\|_2^2\). No physical derivative or curvature rescaling is included in the bound.

There is also an exact uncut longitudinal generator estimate on the physical state: \(\sum_a\|Y_x^a\Psi\|_2^2=\sum_a\|Q_x^a\Psi\|_2^2\le C\|\Psi\|_2^2\) by (3). Large link angular momenta can lie in divergence-free circulating flux. This identity leaves the single-link irrep second moment uncontrolled.


## The full Wilson force in a spatial direction

For a spatial link \(e=(t,x,i)\), use \(G_e^a=X_e^{a,L}S_W\), with the entire original Wilson action in the derivative, and contract it with \(r(x)\lambda^a(t,x)\). In a word whose other marks do not depend on \(e\), Haar integration by parts in the original variables gives
\[
 \int G_e^a e^{-\beta S_W}p_{r(x)\lambda^a,O}\,dU
 =\frac1\beta\int e^{-\beta S_W}X_e^{a,L}p_{r(x)\lambda^a,O}\,dU.
\]
Here \(p_{r(x)\lambda^a,O}\) is the ordered complete Berezin coefficient before gauge integration, including the other sources \(O\). The differentiated spatial link occurs only in its original one-slice fermion density and in any test coefficient explicitly depending on that link. For the indicated link-independent spinor row and independent other marks, the right side has the exact normalized local slice operator
\[
 \widehat{\mathcal G}^{\,i}_r=
 \frac1\beta\sum_{x,a}F^{-1/2}X_{(x,i)}^{a,L}\big(F[r(x)\lambda^a]\big)F^{-1/2}.
 \tag{5}
\]
The full derivative of the spatial gauge potential is already part of the force on the left, so no separate spatial potential derivative remains in (5).

The bound \(\|\widehat{\mathcal G}^{\,i}_r\|\le C_J\|r\|_{\ell^2}/\beta\) follows from the same local odd-operator anticommutator argument used for (4). For completeness, with \(F=LNL^\dagger\), \(L=e^{-c^TAc/2}\), and \(N=\det B\,\Gamma(B^{-1})\), the link derivatives of \(A,B\) have fixed rank and endpoint support. The derivative of the even annihilation exponent commutes with the exponent. The normalized derivative of \(N\) is \((\operatorname{Tr}H)I-d\Gamma(H)\) with \(H=B^{-1/2}(X_e B)B^{-1/2}\); the normalized derivative of \(F\) is therefore a finite sum of dressed quadratic terms and a scalar. The latter congruence uses the unitary \(F^{-1/2}L N^{1/2}\). Its linear coefficient matrix is a product of the exact half-conjugation, a finite-range shear, and the gapped powers \(B^{\pm1/2}\), all with exponentially localized rows. The (H) term expands into a finite sum of outer products of the exponentially localized endpoint columns \(B^{-1/2}e_j\). Multiplying on the appropriate side by the half-conjugated \(C_{x,a,\pm}\) gives localized odd degree at most three. Thus (5) obeys the same Schur summation estimate as (4).

Equations (4) and (5) apply together to mixed directions when the force insertions are separated so that no selected spatial-link derivative hits another mark. In particular, cyclic time separation at least two between the force anchors suffices for force marks alone. The same signed coefficient bound (2) holds in this class. This controls the complete Wilson gauge equation-of-motion source in each direction, with its original action normalization.

## Why pointwise exterior-irrep comparison cannot supply the missing moment

Reducing the spatial action and the Fock multiplier so that they are independent of one selected link does not remove the physical gauge projector. A concrete representation sector of that projector illustrates the difficulty. Fix one spatial plaquette, one of its edges \(\ell\), and the three-edge alternate path between its endpoints. Give those three exterior bonds the same arbitrary spin \(j\), all remaining exterior bonds the trivial representation, and restrict the Fock representation to its invariant vacuum. Gauge invariance at the four vertices then forces the selected link to have spin \(j\) as well: at each vertex two nontrivial irreps can couple to a singlet only if their spins are equal. The sector is nonempty, as shown by the spin-\(j\) plaquette character on the closed loop. It is a closed flux and has zero divergence.

Already on the gauge-invariant kinetic transfer with the vacuum sector, changing only the selected bond from \(K_\beta\) to \(K_{2\beta}\) changes this sector's temporal weight by \((a_{2j+1}(2\beta)/a_{2j+1}(\beta))^{N_t}\). At fixed \(\beta>0\), the Bessel series gives \(a_\nu(2\beta)/a_\nu(\beta)\sim e^{-\beta}2^{\nu-1}\) as \(\nu\to\infty\). There is therefore no bound on this ratio uniform in the conditioned exterior irrep sector, even before adding a scalar cost depending only on \(\beta,N_t\). This is a failure of that pointwise exterior conditioning argument. It leaves open an annealed control of circulating high flux in the original interacting physical Gibbs trace.


## The two-time diagonal sector of an irrep mark

There is a direct restriction on time-averaging arguments for a scalar angular momentum label. Let \(H=f(\nu_\ell)\) be a bounded Hermitian midpoint mark on one bond, acting on the physical space. In an eigenbasis of the positive physical \(T'\), write its eigenvalues \(\lambda_i\) and thermal weights \(w_i=\lambda_i^{N_t}/Z_m\). Then for \(0<n<N_t\),
\[
 \frac{\operatorname{Tr}_{\rm phys}((T')^{N_t-n}H(T')^nH)}{Z_m}
  -\left(\frac{\operatorname{Tr}_{\rm phys}((T')^{N_t}H)}{Z_m}\right)^2
 \ \ge\ \sum_i w_i |H_{ii}|^2-\left(\sum_i w_i H_{ii}\right)^2\ \ge\ 0.
\]
Every off-diagonal term in the first spectral sum is nonnegative. The same diagonal lower bound persists under any nonnegative average over separated times with total weight one. In a transfer that commutes with the irrep label, the two-time expression equals the full one-time second moment at every time. This occurs in the gauge-invariant kinetic model above. Thus suppression of circulating high labels cannot be deduced from negative temporal correlation or from positivity of the transfer alone. The formula concerns scalar irrep marks; an odd fermionic current requires its own spectral estimate.

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage25_20261124/source_transfer_theorem.md
[locality]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage25_20261124/wilson_source_locality.md
