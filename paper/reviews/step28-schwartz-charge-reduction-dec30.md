# Step 28: localized charge matrix elements and restriction to the target cyclic subspace

This is a written reduction of both Schwartz extensions previously left unwritten in the article. It uses the actual selected original-law local Ward, energy, cone and low-current hypotheses stated in the construction; the marked finite-lattice source and the continuum hypotheses are still supplied by the preceding steps. In particular it does not assert convergence of localized charges on the whole of the smooth energy domain.

Let $H\ge |\mathbf P|$ be the physical Hamiltonian on the selected sector and $Q,Q^*$ its closed charge pair, normalized by the actual Ward algebra. Let $\mathcal A$ be the algebra of the physical field operators on the common smooth energy domain. Energy bounds are understood in graph norms: a fixed finite product of fields smeared with Schwartz functions is continuous multilinearly into each $D((1+H)^k)$ on the vacuum. The charge estimate is $\|Q\psi\|+\|Q^*\psi\|\le C\|(1+H)^{1/2}\psi\|$. Compact-supported local words, the exact graded commutator with the localized charge and the fixed-time vacuum spectral identity are the previously proved inputs, as in [Locality, Lemma 2 and Theorem 3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b4346e930d05573fed3e9195a833a0b2f9787c86/n1/research/overlap_adjoint_20261205/overlap_locality_dec26.md), and [Norm charges, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b4346e930d05573fed3e9195a833a0b2f9787c86/n1/research/overlap_adjoint_20261205/overlap_norm_charges_dec26.md).

## Fixed-time matrix elements on the Schwartz word domain

Take $h_R(t,\mathbf x)=t_0(t)b(\mathbf x/(R+1))$ as in the literal `Paper.IsChargeSequence`: both factors are real compactly supported, $\int t_0=1$ and $b=1$ near zero. The fact that the product is Schwartz at $R=0$ makes the factors smooth: restrict to spatial zero to read $t_0$; restrict to a time where $t_0\ne0$ to read $b$. Thus the original current estimate applies even without a separately assumed differentiability of $t_0,b$. Let $Q_R=J_4(h_R)$. The support/cutoff data are fixed in the rescaled coordinates. For each energy-bound seminorm of $h_R$ there is one polynomial in $R$ bounding it, by the chain rule; consequently $\|Q_R\psi\|\le C(1+R)^M\|(1+H)^k\psi\|$ for some fixed finite $M,k$.

For Schwartz words $A,B$ and a smooth compact cutoff $\xi$ equal to one near zero, replace each test profile $f$ by $f^{(L)}(x)=\xi(x/L)f(x)$ with $L=(R+1)^{1/4}$. Denote the resulting compact words by $A_L,B_L$. The Schwartz seminorms of $f^{(L)}$ are uniformly bounded, and $f^{(L)}-f=O(L^{-K})$ in every fixed seminorm for every $K$. Telescoping the finitely many field factors using the graph energy bounds gives
\[
 \|(1+H)^k(A_L-A)\Omega\|+\|(1+H)^k(B_L-B)\Omega\|=O(L^{-K})
\]
for every fixed $k,K$. The same applies to adjoint words and $C_L=A_L^\dagger B_L$; in particular $M_L=\max(\|C_L\Omega\|^2,\|C_L^\dagger\Omega\|^2)$ is bounded independently of $L$. Split into definite parity; only the case $C_L$ odd contributes to the charge vacuum matrix element. All supports lie in a common double cone of radius $\varrho/2\le C L$, and the local commutator identity applies for large $R$ because the plateau in $b(\mathbf x/R)$ contains this cone with the fixed time support margin.

By the exact local identity and $Q\Omega=0$,
\[
 \langle B_L\Omega,(Q_R-Q)A_L\Omega\rangle
  =\pm\langle C_L\Omega,Q_R\Omega\rangle .
\]
The precise support-uniform estimate in Locality (8), not an unspecified compact-word convergence constant, gives
\[
 \|\mathbf1_{|\mathbf P|<d} C_L\Omega\|\le C_0\sqrt{M_L}\,\varrho d\le C Ld.
\]
On the shell $2^{j-1}/R<|\mathbf P|\le2^j/R$, the original vacuum-current formula and the rapid decrease of $\widehat b$ give $\|E_jQ_R\Omega\|\le C_N 2^{-jN}R^{1/2}$, with analogous $CR^{1/2}$ on $|\mathbf P|\le1/R$. This estimate only uses the fixed time profile and the spectral measure bound, including possible massless components. Orthogonal shell Cauchy–Schwarz therefore bounds the entire matrix element by
\[
 C L R^{-1/2}\sum_{j\ge0}2^{-j(N-1)}=O(R^{-1/4}).
\]
where $N>1$. Finally replace $A_L,B_L$ by $A,B$. The error is at most $O((1+R)^M L^{-K})$ by the above current graph bound, plus a vanishing global charge error by its square-root energy bound. Choose $K>4(M+1)$. This proves the literal weak matrix-element limit for every pair from the finite Schwartz-word domain, with any fixed admissible profile, and likewise for the adjoint current. No uniform compact-support convergence constant or general strong convergence is used.

## Restriction to the literal target Hilbert space

The paper's target field roster consists of the two gluino bilinears and all strength–spinor components; the supercurrents are fixed linear combinations of these. Let $\mathcal H_{\rm tgt}$ be the closed cyclic span of their finite products on the vacuum and $\mathcal D_{\rm tgt}$ the algebraic span of their Schwartz-word vectors. The already established covariance, translations and energy bounds restrict to this subspace (covariance preserves the literal roster and the closure reduces the unitary translations). For a compact target word $A_L\Omega$, the actual complex-profile localized approximation from [Norm charges, Theorem 1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b4346e930d05573fed3e9195a833a0b2f9787c86/n1/research/overlap_adjoint_20261205/overlap_norm_charges_dec26.md), transported by the genuine same-sector low-current embedding in [the all-label graph-limit source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b4346e930d05573fed3e9195a833a0b2f9787c86/n1/research/post100_actual_physical_source88_20261230/B7/U06-U11-D12-actual-all-label-localized-supercharge-graph-limit-via-canonical-low-phase-current-embedding-dec30.md), converges strongly to $Q A_L\Omega$. Its approximants are literal target supercurrent smearings on the target vector and thus lie in $\mathcal H_{\rm tgt}$. Therefore $Q A_L\Omega\in\mathcal H_{\rm tgt}$. The adjoint is approximated by the corresponding conjugate current with the same complex time profile, not by taking adjoints of the approximate charge.

For a target Schwartz word $A\Omega$, compact cutoff approximation in the $H^{1/2}$ graph gives $Q A_L\Omega\to Q A\Omega$ and likewise for $Q^*$. Closedness of $\mathcal H_{\rm tgt}$ now proves both charges have values in $\mathcal H_{\rm tgt}$ on $\mathcal D_{\rm tgt}$. This is precisely the codomain in `Paper.Supersymmetry.Q, Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H`. The target does not require that their images belong to the algebraic word domain, and no closure of the literal26 field list under every SUSY variation is necessary. The algebra and adjoint are the already constructed forms restricted to this domain. There is no need for all-Schwartz strong convergence of the complex-profile approximants, whose negative-energy norms can grow too fast for such an inference.

This resolves both written Schwartz extension gaps conditional on the actual preceding energy, locality, selected phase-current and charge assumptions. It supplies no new proof of those assumptions or finished Lean T28.

Independent U10 and Cold2 scoped ACCEPT: [actual Step28 review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8230396647) and [final fixed-profile clarification](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8230426440). The real spatial cutoff may have either sign; the Fourier shell upper uses smooth compact support and rapid decrease, while locality uses the plateau. The generic fixed-profile spectral norm grows as R^1/2 when its spectral reading is nonzero. Final PDF-only cold read 20/20.
