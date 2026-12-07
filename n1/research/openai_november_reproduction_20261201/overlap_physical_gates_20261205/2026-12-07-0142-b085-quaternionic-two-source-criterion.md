# B08.5: exact nullity-two criterion for an actual massless chiral-even two-source term

> **Untwisted physical support:** the current main [all-collar index theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/nonabelian_center_index.md) gives \(I\in4\mathbb Z\) at \(B=0\). Thus the nullity-two stratum in the criterion below is empty there, and the normalized contact-subtracted chiral-even two-source term vanishes exactly at massless finite cutoff. The criterion remains meaningful if flux or regulator is changed; it is not a claim about a tuned \(m_N\) Ward mass.

Fix the original finite AP regulator, canonical half-overlap \(D\), physical mass \(D_m=D+m(1-D)\), and oriented fine adjoint Majorana Pfaffian. Work on the actual strictly admitted Wilson-kernel-gapped support with positive bare density, not a new distribution. This extends the Pfaffian cofactor identity from 01:12. It does not identify a full canonical Ward mass.

### Quaternionic chirality rules

Use the spin basis \(\gamma_j=\sigma_2\otimes\sigma_j\) for \(j=1,2,3\), \(\gamma_4=\sigma_1\otimes I\), \(\gamma_5=\sigma_3\otimes I\) (the ordered fourfold product). The antiunitary \(J=(I\otimes i\sigma_2)K\) obeys \(J^2=-1\), commutes with every \(\gamma_\mu\) and with \(\gamma_5\); here \(K\) is ordinary complex conjugation in this real adjoint color/site frame. Adjoint links and the original AP seam signs are real, so \(J\) commutes with the Wilson kernel \(H_W\), its sign, and \(D\). Therefore \(k_+=\dim_{\mathbb C}(\ker D\cap S_+)\) and \(k_-=\dim_{\mathbb C}(\ker D\cap S_-)\) are individually even. In particular
\[
 k=k_++k_-,\quad I=k_+-k_-,\qquad k\equiv I\pmod4.
\]
An exact two-dimensional overlap kernel always has \(I=+2\) or \(I=-2\). All index-\(4\mathbb Z\) components, including index zero with accidental paired modes, are excluded from a two-source residue. An index-\(\pm2\) component without a certified minimal kernel is not automatically a nullity-two witness. On each connected open gapped component, spectral analyticity shows its attained minimum nullity is generic (nonvanishing of a corresponding rank minor somewhere; the real-analytic zero set of that minor has Haar measure zero). This observation does not assert that the minimum on every such component is the index bound.

### Original Pfaffian has a sign-definite linear coefficient

Normalize the overall Pfaffian orientation using \(W_1>0\). Since \(D_m^\dagger D_m=D^\dagger D+m^2(1-D^\dagger D)\), the literal Pfaffian \(W_m=\mathrm{Pf}(CD_m)\) has no zero for real \(m>0\), and \(W_m>0\) there on every gapped history. By normality and \(\gamma_5\)-Hermiticity, nonreal conjugate eigenvalue pairs have the same multiplicity. Each nonreal eigenspace is quaternionic by the preserving antiunitary \(J\gamma_5\), which squares to −1 and brings the conjugate eigenvalue back; both eigenvalues have equal multiplicity \(2e_\lambda\). Thus the exact real polynomial is, with \(L_\lambda=|\lambda|^2\in(0,1)\),
\[
 W_m=W_1\,m^{k/2}\prod_{\operatorname{Im}\lambda>0}
          [L_\lambda+(1-L_\lambda)m^2]^{e_\lambda}.
\]
The eigenvalue \(1\) contributes no factor; the sign and constant follow at \(m=1\) and then polynomial uniqueness. In particular \(W_m\) has nonnegative coefficients, and \([m]W_m>0\) exactly when \(k=2\). \(W_{-m}=(-1)^{k/2}W_m\) pointwise; in index-\(4\mathbb Z\) this implies exact evenness at nonzero finite mass, not just at \(m=0\).

### Equivalent, exclusion and construction tests

Let \(d\mu\) be the exact bare Wilson–Haar/collar measure; \(Z_m=\int W_m\,d\mu\), with \(Z_0>0\) because the flat AP field is invertible and lies in the positive-density interior. Reuse the prior cofactor calculation for \(A_m=(1-D)D_m^{-1}\):
\[
 \left[\lim_{m\downarrow0}\frac{\int W_m A_m\,d\mu}{Z_m}\right]_{\rm even}
 =\frac1{Z_0}\int_{\{k=2\}} ([m]W_m)\,\Pi_0\,d\mu,\qquad
 \operatorname{Tr}(\text{left side})=\frac{2[m]Z_m}{Z_0}.
\]
This is a positive semidefinite matrix, with no possible cancellation between opposite-index sectors. The trace is gauge invariant. A single **strict interior** positive-density \(k=2\) history suffices for strict nonzero trace: the Wilson index is locally constant at its gap, while the first nonzero singular value of \(D\) forces \(k\le2\) in a small neighborhood. The index lower bound forces \(k\ge2\). Thus \(k=2\) on an open set of positive bare measure. Conversely if the trace is nonzero, this stratum has positive measure and supplies a witness. Boundary points of zero bare weight alone do not suffice. When the regulator is restricted to any positive subset with \(I\in4\mathbb Z\), its contact-subtracted chiral-even two-point function is identically odd in the signed physical mass wherever the finite-volume denominator is nonzero.

This turns the remaining fixed-volume question into a sharp existence test for an actual index-\(\pm2\) minimal kernel in the admitted original collar. The certified index −4 seed is unrelated to this *two*-source residue, though it can affect four-source polynomials. Neither the formula nor the seed proves anything about the original \(m_N\) trajectory or a cutoff-uniform soft mass. Earlier finite-spacing exploratory Wilson ensembles did see adjoint/fundamental index mismatches [Edwards–Heller–Narayanan](https://arxiv.org/abs/hep-lat/9806011); their result does not test this particular literal collar. The comparison [Fodor et al.](https://arxiv.org/abs/0905.3586) gives continuum-limit evidence for integer charge, not a pointwise finite-cutoff exclusion in the current regulator.

Independent audit checked the antiunitary gamma transformation, rank-minor and strict open criteria, and orientation/trace factor. Exact modular regression (4950 sign-parity fixtures over F_1009 and explicit spin matrices) matched the Pfaffian parity and Clifford/quaternion identities; no physical index-two configuration is asserted.