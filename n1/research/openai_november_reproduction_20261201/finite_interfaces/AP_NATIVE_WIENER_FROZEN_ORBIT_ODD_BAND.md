# Separated native odd band on small inhomogeneous irreducible frozen Wilson orbits

Use the actual original Wilson–Majorana canonical fixed-background transfer, \(a=1/N\), physical AP circumference one, identity temporal representative with exact Haar seam projection, and \(m=\mu/N,\ |\mu|\le1\). Time-independent spatial links may be spatially inhomogeneous and noncommuting. Work in a common fixed trivialization. For \(B_i(x)=\operatorname{Ad}U_i(x)-I\), require the spatial matrix Fourier Wiener bound
\[
 \sum_{n\in(\mathbb Z/N)^3}\|\widehat B_i(n)\|_{\rm op}\le a\varepsilon,\quad i=1,2,3,\qquad 0<\varepsilon\le10^{-8}.
\tag{1}
\]
The norm uses the normalized Fourier coefficient. Assume the centralizer of the actual based spatial loop holonomies is the fundamental \(SU(2)\) center. The lower bound here is on *all such sufficiently small frozen spatial fields* on their full spatial gauge orbit, not a fixed translationally invariant background, and not an estimate on the size of this chart under the fluctuating Wilson law.

For the original unit onsite color Clifford rows, \(U=i p_1p_2p_3\), keep the native A-only balancing \(A=\cosh(\operatorname{ad}(aH)/2)U\); \(H\) is the physical positive Fock Hamiltonian with zero ground energy. For all sufficiently large \(N\), the original centered positive AP spectral measure of \(A\) on the exact orbit-invariant trace satisfies
\[
 \nu_{A,\mathrm{orb}}\{15<Ng<24\}\ge c_0N^{-9},\qquad c_0=e^{-12}/Z_* >0,
\tag{2}
\]
where \(g\) is dimensionless energy difference and \(Z_*\) below is a uniform upper bound on the original fixed-history AP Fock partition. No reference odd norm is divided out.

## Wiener control of the native one-particle graph

Write Fourier Nambu vectors using blocks at \(n\) (particle momentum \(n\), hole momentum \(-n\)), with the Euclidean norm in each block, and \(\ell^1\) of these block norms. A multiplication by a matrix field with Fourier Wiener norm \(u\) has induced \(\ell^1\) and \(\ell^2\) norms \(\le u\) by convolution and Young. Its compositions with the free shifts, their adjoints, and the Nambu transpose/charge-conjugate variants have the same estimate: the factors introduced by a shift or an adjoint are unit phases and Fourier-index permutations. This gives the same bound both for the covariant shift perturbation and its adjoint; no claim is needed that the adjoint of an arbitrary matrix has the same \(\ell^1\) norm.

Use the canonical pinned one-particle Nambu conjugation
\[
 b=4+m-\tfrac12\sum_i(T_i+T_i^\dagger),\qquad
 P=i\sum_i(\epsilon_{\rm spin}\sigma_i)(T_i-T_i^\dagger)/2,\quad
 S=\begin{pmatrix}I&P^\dagger\\0&I\end{pmatrix}
    \operatorname{diag}(b,(b^{-1})^T)
   \begin{pmatrix}I&0\\P&I\end{pmatrix}.
\]
The free comparison is at the *same* bare mass. Bounds \(\|\Delta b\|,\|\Delta b^T\|,\|\Delta P\|,\|\Delta P^\dagger\|\le3a\varepsilon\) hold in the two specified norms. Free \(b_0\) is Fourier-block diagonal with spectrum in \([1/2,8]\); its inverse has norm \(\le2\). A Neumann estimate gives actual \(b^{-1}\) and its transpose norm \(\le4\), their differences bounded by \(24a\varepsilon\) using the resolvent identity. Triangular factors of \(S\) have norms \(\le5\) (free \(\le4\)); actual and free middle factors have norms \(\le9\). Positivity of the actual Hermitian \(S\) follows by factorization and positivity of \(b\) in \(\ell^2\). Free \(S_0\succeq I/128\) from the inverse norm of the triangular factor and the middle factor lower bound. Telescoping gives \(\|S-S_0\|\le2000a\varepsilon\) in both norms (sum the two triangular errors plus at most \(27a\varepsilon\) for the middle).

For \(\lambda\ge0\) the block-diagonal free resolvent norm is at most \((\lambda+1/128)^{-1}\) in both norms. Since \(2000a\varepsilon\cdot128<1/2\), the actual resolvent is bounded by twice that. The real positive-log resolvent identity therefore gives
\[
 \|\log S-\log S_0\|\le512000a\varepsilon.
\]
The signed physical generator \(D\) on Nambu space uses the original sign/transpose convention for the creation branch, and \(D_0\) its free counterpart. In the transpose variant apply the same factorization estimates to the transposed original factors, not a generic transpose bound on an induced \(\ell^1\) norm. Thus in both chosen norms \(\|D-D_0\|\le L\varepsilon,\ L=10^6\). This is a controlled perturbation of the original one-particle generator, with no translation invariance of the actual field and no extensive norm factor.

## Keep the physical size of the onsite spectral overlap

In the free comparison the positive branch energies are \(N E_N(2\pi n/N,m)\), with exact Wilson cosh formula as in the pinned fixed-flat AP proof. Uniformly in \(|\mu|\le1\) they tend at fixed \(n\) to \(\sqrt{(2\pi|n|)^2+\mu^2}\) (the zero-mode interval is also uniform). The elementary global lower estimate \(N E_N(2\pi n/N,m)\ge c\|n\|_\infty\) for centered representatives follows using \(\sin x\ge2x/\pi\) at \(|x|\le\pi/2\), and the Wilson diagonal defect bounded below when a coordinate exceeds \(\pi/2\). Consequently for all sufficiently large \(N\), the free spectral window \(5<E<8\) is exactly the free positive branches with \(|n|=1\), the six Fourier blocks, and the free spectrum has distance \(\ge1/2\) to the rectangle boundary \(\Gamma=\partial([5,8]+i[-1,1])\). Fourier-block diagonality gives a free resolvent bound 2 on \(\Gamma\) also in the block Wiener induced norm. Since \(L\varepsilon\le1/100\), the actual resolvent bound is at most 4. For the orthogonal spectral projections \(Q,Q_0\) cut on the actual and free generators by \(\Gamma\), the difference has
\[
 \|Q-Q_0\|_{\ell^1\to\ell^1}\le \frac{10}{2\pi}\,8L\varepsilon<14L\varepsilon.
\tag{3}
\]
For the actual self-adjoint signed generator this is the positive creation projection onto energies \(5<E<8\). The use of a fixed isolated low physical-energy window is essential.

Let \(r_v\) be the complexified Nambu coefficient of \(\sum_i v_i p_i\) for \(v\in\mathbb C^3\). Each Fourier block has norm \(\sqrt2 N^{-3/2}|v|\) by the onsite normalization and color orthogonality. The free positive shell Gram is \(6N^{-3}I_3\) (Majorana conjugation exchanges positive and negative on the inversion-stable shell, and distinct colors are orthogonal). For \(v\ne0\) set \(z_v=Q_0 r_v/(\sqrt6N^{-3/2}|v|)\). This has unit Euclidean norm and block \(\ell^1\) norm \(\le\sqrt6\) by its six-block support. Therefore
\[
 \begin{split}
 \|Q r_v\|_2
 &\ge |\langle r_v,Q z_v\rangle|\\
 &\ge \sqrt6 N^{-3/2}|v|
 \left(1-\sqrt2\,\|Q-Q_0\|_{\ell^1\to\ell^1}\right)
 \ge \tfrac12\sqrt6N^{-3/2}|v|.
 \end{split}
\]
This is the step that fails with only an unweighted \(\ell^2\) perturbation: the pointwise onsite coefficient \(N^{-3/2}\) would be lost in bounding the error. The actual three-column Gram thus dominates \((6/4)N^{-3}I_3\). The actual vacuum-to-three-creation component of \(U\) with all three quasiparticles in \(Q\) is their exterior product, with squared mass at least \((6/4)^3N^{-9}\). Lower-order internal contractions in the blade have only one creation and cannot cancel that component, even though the inhomogeneous background mixes colors and momenta. Every such excitation has total physical energy strictly between 15 and 24. A choice of CAR vacuum on possible zero blocks does not affect this positive window.

## Exact orbit projection and the original AP scale

The stabilizer of the entire link field under spatial site gauges is canonically the common centralizer of its based loop holonomies: parallel transport determines every site gauge element from its base value and consistency is exactly commuting with the holonomies. By the irreducibility hypothesis it consists only of constant \(\pm I\). Both act trivially on adjoint Fock space. On the orbit \(\mathcal G/G_H\), the physical Gauss invariant sections of the covariant Fock bundle are exactly \(\Psi(kU)=R(k)v,\ v\in\mathcal F^{G_H}\), with equal norm by Haar and no competing local-singlet factor. Here \(\mathcal F^{G_H}=\mathcal F\); equivalently the normalized original residual seam integral in the AP trace is the identity on Fock space. The sitewise blade is the color determinant singlet and transports consistently. This is the full gauge projection *on this frozen orbit*, not the operator obtained when the measure integrates different orbits at successive slices.

The \(\ell^2\) generator bound and ordered singular-value comparison give physical energies bounded below in counting by the free energies minus \(L\varepsilon\), including the possible zero block. The original thermal normalization (after canceling the common scalar fixed-gauge vacuum factor) therefore obeys
\[
 Z_{\rm orb}\le Z_*=\exp\!\left(C_{\rm mult}\sum_{n\in\mathbb Z^3}
             e^{-\max(0,c\|n\|_\infty-L\varepsilon)}\right)<\infty
\]
with a fixed mode multiplicity, using \(\log(1+x)\le x\). In the centered trace \(|A_{ij}|^2 e^{-(E_i+E_j)/2}/Z_{\rm orb}\), retain one ground-state row and those three-creation states. A-only balancing and odd-cutoff midpoint interpolation both multiply the entries by factors \(\ge1\). The three-particle thermal factor is \(\ge e^{-12}\). This proves (2) with margin.

**Genuine inhomogeneous examples.** In fundamental quaternion convention take \(U_1=\exp(a\varepsilon e_1/8)\), \(U_2=\exp(a\varepsilon e_2/8)\) and \(U_3(x)=\exp(a\varepsilon e_3\cos(2\pi x_1/N)/8)\), \(e_i\) unit imaginary quaternion axes. The normalized Wiener norm of the cosine is one; quaternion adjoint generators have norm two. The matrix Fourier convolution algebra and exponential series bound each \(\widehat B_i\) by \(e^{a\varepsilon/4}-1\le a\varepsilon\). The two axis-winding holonomies \(\exp(\varepsilon e_1/8),\exp(\varepsilon e_2/8)\) are noncentral and have distinct maximal tori, so their common centralizer is the center. The 12 plaquette is noncentral, from the nonzero cross term and nonzero scalar anticommutator of its two root links; the third link is spatially nonconstant. Setting \(\varepsilon\) small is not taking the field to identity before the cutoff: its continuum connection and curvature can be nonzero. Fluctuating time histories, stable likelihood of this chart, and the actual interacting near-pole odd signal remain open. No score claim.

The companion passed 3,202 exact checks: finite Fourier convolution, arithmetic constants, rational shell-to-spectator CAR Gram perturbations, and noncentral quaternion link mechanisms. It is an algebra replay, not an integration over the fluctuating Wilson law.
