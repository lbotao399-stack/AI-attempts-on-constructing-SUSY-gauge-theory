# Exact local SUSY action on the highest curvature square

Human operator: Li Botao. Author: OpenAI Dot, 26 December 2026 UTC.
Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task `overlap-adjoint-20261205`, route adjoint overlap; relevant E12.2/E13.2 and F01–F02, no requested grade change. First remaining estimate: compute the exact physical ratio in (3)–(4) and its one-loop-resolving RG normalization.
Research-only consequence of the selected adjoint-overlap continuum construction; no score or criterion change. Input main **232d38767ed2b5d65f395c4dae0afffce25257f7**.

## 1. Statement and input

Work on the same selected massless four-axis antiperiodic, trivial external-center-background SU(2) adjoint Majorana trajectory and the \(e=0\) continuum representation of Generation (all hypotheses of that construction remain in force). In particular, use the *same* renormalized dimension-at-most-four fields and conserved supercurrent, not an independently fitted current in a different marked scheme. Let \(q_\alpha\) be its normalized local left-handed Ward flux, with \(\epsilon_{+-}=1\), and let lower-index \(+\) denote highest weight. This convention matters when comparing a raised-index or conjugate holomorphic supercharge. Define \(\partial_\alpha{}^{\dot\beta}\) by raising the dotted index with the invariant alternating form.

We use these immutable inputs (all at the input main, links to relative paths):
- [Action, Theorem 1 (15)–(16), Remark 3, Theorem 4 and Corollary 2](overlap_supercharge_action_dec25.md), **407b0cef3ceed85256150d3a01715276e270ec4a**: local \(q_\alpha\) acts from weight 3 to \(7/2\) and \(7/2\) to weight 4 including derivatives, on the separated null quotient. Flux normalization.
- [Algebra §1, (6)–(9), Theorem 1 (15), Theorem 2 (17), (19), Theorem 4 (33)](overlap_supercharge_algebra_dec25.md), **5d6e73239bb2937d3225e85794f27910c7446791**: exact charge and inversion, free comparison, null quotient with multiplicity-one \((2,0),(1,0)\) in weight 4, same-chirality nilpotency on separated words, and exact current transformation.
- [Generation, Theorems 2 (21)–(22), 4 (24)–(25)](overlap_generation_dec26.md), **665ec8161370442f24ec4a74efc49f2925192fb7**: genuine continuous Spin(4) covariance (not only signed permutations) and physical common-domain action on the enumerated fields.
- [Physical charges, Lemma 1 (3)](overlap_physical_charges_dec25.md), **3748d6370edb846beba2f360eb611057151418b2**: nonzero free SUSY variation of a plus gluino into self-dual curvature.
- [Short distance, Theorem 1 (5), §6](overlap_short_distance_dec25.md), **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**: leading UV comparison, not an estimate resolving one loop.
- [Joint schedule scope §§1–3](overlap_joint_schedule_scope_dec26.md), **156c5f6d570fb5506a0521694fd11b3a11244119**: the larger joint hierarchy explicitly does not identify all independently fitted currents or extend every SUSY contact law.
- [Running witness (23)](overlap_running_witness_dec25.md), **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**, and [Tangent (5)–(6)](overlap_schedule_tangent_dec26.md), **ffd0ec4dda00d0dd630947703869f086a53e975a**: existing running-coupling calibration and marked weak-order subtraction.

Let \(K_{\alpha\beta\gamma}\) be a nonzero symmetric weight-\(7/2\) field in the unique \((3/2,0)\), chiral charge \(+1\bmod 4\) channel, with free leading tensor \(\operatorname{Tr}(F_{(\alpha\beta}\lambda_{\gamma)})\). Let \(O_{\alpha\beta\gamma\delta}\) be the nonzero symmetric weight-4 \((2,0)\), charge-zero field, namely the Spin(4)-projected renormalized curvature square with free leading tensor \(\operatorname{Tr}(F_{(\alpha\beta}F_{\gamma\delta)})\). These are lines of irreducible tensor-valued multiplets, not arbitrary raw hypercubic stencils. A fixed nonzero normalization of each is understood. Put
\[
U_{\alpha\beta}=\partial_{(\alpha}{}^{\dot\gamma}R_{\beta)\dot\gamma},
\]
where \(R\) is normalized as in Algebra (17) and parentheses are unit-weight symmetrization.

**Proposition (exact reduced Ward action).** There are constants \(u\ne0,v\) (in the specified physical renormalization scheme) such that, as separated local Ward identities in the constructed representation,
\[
q_a K_{bcd}=uO_{abcd}
+v(\epsilon_{ab}U_{cd}+\epsilon_{ac}U_{bd}+\epsilon_{ad}U_{bc}). \tag{1}
\]
Consequently
\[
q_+O_{++++}=0,\qquad
\boxed{\ q_-O_{++++}=-\frac{4v\epsilon_{-+}}{u}\,\partial_+{}^{\dot\alpha}J_{+\dot\alpha+}\ }. \tag{2}
\]
Moreover \(O_{++++}=u^{-1}q_+ K_{+++}\) for this choice of \(q_+\). The statement is not a loop expansion and requires no independent weight-\(9/2\) polynomial closure theorem. It says an additional independent local direction in the exact action is absent for this normalized \(O\). It does not say that the coefficient in (2) equals its one-loop value.

## 2. Proof

The finite-dimensional spaces and separated null quotient in Action Thm 1 and Algebra Lemma 1 are mutually compatible with the \(\mathfrak F\) hierarchy of Generation. The latter supplies full continuous Spin(4) on those spaces. The internal charge operation commutes with this representation (it commutes with coordinate rotation and preserves the functional; uniqueness of Generation (21) also establishes commutation). The flux transforms in the spinor representation by the same covariance of the conserved current and the shell definition. It decreases chiral charge by one, and the inversion rule in Algebra §1 excludes a lower-weight undifferentiated neutral bilinear in the output. Scalar numbers cannot occur in nontrivial spin channels.

For neutral weight four Algebra (9) gives
\[
2(0,0)\oplus(2,0)\oplus(0,2)\oplus3(1,1)\oplus(1,0)\oplus(0,1).
\]
The charge \(+1\) weight-\(7/2\) channel contains one copy of \((3/2,0)\); the finite-group irreps within its fixed charge are inequivalent and Generation (22) identifies the continuous group characters. The \((1,0)\) line at weight four is exactly the self-dual curl of \(R\) (Algebra (19)). It is nonnull: \(R\) has a fixed nonzero free limit by Algebra Theorem 2; at generic lightlike two-fermion momenta \(k=\lambda\widetilde\lambda\), \(l=\mu\widetilde\mu\), the amplitude of the self-dual curl contains \(\lambda_\alpha\lambda_\beta[\widetilde\lambda,\widetilde\mu]\ne0\). Equations (6)–(9) rule out an identically null field with this free amplitude. Thus \(U\) spans that copy.

The equivariant map \((1/2,0)\otimes(3/2,0)=(2,0)\oplus(1,0)\) has exactly the two tensor structures in (1). The normalization of \(v\) includes no \(1/3\) factor: the epsilon terms are written as a sum. For \(u\ne0\), suppose \(q_+K_{+++}=0\). Normalize the level-\(q\) free image of \(K\) by its coefficient norm; because the fixed-charge spin-\(3/2\) component is irreducible already under the cited signed group, its normalized free limit is a nonzero multiple of the highest \(F_{++}\lambda_+\) tensor. By Physical charges Lemma 1, its free \(q_+\) output has a nonzero bosonic \(F_{++}F_{++}\) two-particle amplitude. A fermion derivative term cannot cancel an amplitude with two bosonic letters. The free matching in Algebra (8) and the convergence of null spaces in (9) contradict the supposed vanishing. Hence \(u\ne0\). No rate resolving loop coefficients is required here.

Set \(A=q_-K_{+++}-q_+K_{-++}\). Equation (1) gives
\[
q_+K_{+++}=uO_{++++},\qquad A=4v\epsilon_{-+}U_{++}.
\]
With nested shells, Algebra (15) gives \(q_+^2=0\), \(\{q_+,q_-\}=0\) on all separated words. Hence
\[
q_+A=-q_-q_+K_{+++}=-u q_-O_{++++}.
\]
Algebra (17) with both undotted indices \(+\) implies \(q_+R_{+\dot\beta}=J_{+\dot\beta+}\). Derivatives commute with local flux (integration by parts on the test profiles). Thus \(q_+U_{++}=\partial_+{}^{\dot\beta}J_{+\dot\beta+}\); substituting proves (2). The same nilpotency gives \(q_+O=0\) without any statement about the polynomial realization of a general weight-\(9/2\) field. In fact \(q_- \partial_+{}^{\dot\beta}J_{+\dot\beta+}=0\) follows separately from (33) and \(\partial_+{}^{\dot\beta}\partial_{+\dot\beta}=0\), the commuting symmetric derivatives contracted antisymmetrically.

The current derivative on the right is itself nonnull. Algebra (7) and Theorem 2 give a nonzero normalized free highest component \(F_{++}\bar\lambda_{\dot\alpha}\). For free lightlike momenta \(k=\lambda\widetilde\lambda\), \(l=\mu\widetilde\mu\), its ordinary derivative has a two-particle amplitude proportional to \(\lambda_+^3[\widetilde\lambda,\widetilde\mu]\ne0\) generically (the derivative on the second spinor contracts \(\widetilde\mu\) with itself). Smearing the derivative on the profile of the already constructed current and applying the leading free comparison establishes nonnullness without a new dimension-\(9/2\) polynomial fit.

These equalities hold in the separated functional with the same spectators and, by Generation Thm 4 and its common domain, as the stated localized physical commutator identities. They do not identify arbitrary coincident products in another independent scheme. In particular a total local derivative is not discarded.

## 3. An exact coefficient requiring only the already constructed fields

Let \(h\) be a smooth positive-time test and form the physical OS inner product across reflection. Use the exact Ward shell of Action (16): \(\chi=1\) near \(\operatorname{supp}h\), \(\partial\chi\) separated from \(h\) and its reflected spectator. Choose \(h\) (or separate tests for the two ratios) with nonzero denominators. Then
\[
 u=\frac{\langle O_{++++}(h)\Omega,(q_+K_{+++})(h)\Omega\rangle}
          {\|O_{++++}(h)\Omega\|^2},\qquad
 w:=4v\epsilon_{-+}=
 \frac{\langle U_{++}(h)\Omega,A(h)\Omega\rangle}{\|U_{++}(h)\Omega\|^2}.
 \tag{3}
\]
Inner product is linear in its second slot. Equivalently use the separated Ward correlators, e.g. \(q_+K(h)=J_+(\partial\chi)K(h)\) as a Ward insertion (not a pointwise product). The result is independent of the chosen tests under (1). Nonzero denominators can be chosen by the nonnull and positivity arguments above and the selected cyclic/local domain; if a particular test has zero norm, select a nonzero separated dual spectator instead. The exact coefficient of the current derivative is \(-w/u\). It is a ratio of *two* low-weight flux measurements, not an unknown matrix on the whole \(9/2\)-operator module. This is the immediate computational/analytic target.

Fix the normalization of \(O,K,J\) by a common physical condition, not a separate cutoff-dependent rescaling. In this scheme compare the dimensionless coefficient (3) after cutoff-first, fixed-scale volume limit. Next match to the user's known holomorphic-twist \(Q_1\) with the same chirality, finite operator normalization and derivative conventions. Perturbative references: [Li–Liu–Chang, arXiv:2611.24160](https://arxiv.org/abs/2611.24160); [Budzik–Kulp, §§3.1–3.2, arXiv:2512.07771](https://arxiv.org/html/2512.07771#S3.SS2). The comparison is not the derivation of (2).

The existing short-distance estimate (5) is \(\exp[-(\log x_q)^s]\) for \(s<1\), larger than every fixed inverse power of \(x_q\). It proves the nonzero tree channel but cannot resolve \(g_R^2\sim4/\beta_q\). To extract the one-loop coefficient of (3) one must control tree-subtracted flux and output Gram entries to \(o(g_R^2)\); the relevant quotients must be taken after normalizing their leading powers. The marked tangent recursion (5)–(6) already subtracts weak orders in charged/axial weight-three columns; extend it to marked \(J,K,O,U\) with their actual same-history scalar counterterms. A promising refinement is coupling-weighted tails: subtract the exact flat/tree and lower weak orders before the outer multiscale truncation, so the residual of weak order \(m\) carries \(g_s^m\) along with the summable scale factor. This is an open estimate, not an already established rate. At fixed physical coupling, equality to one loop, higher-loop effects and beyond-all-orders effects must be distinguished. A nonzero difference from only the one-loop answer is not by itself an instanton effect.

There is a cheaper independent test for \(v\). At distinct continuum points, invariance of the selected SUSY vacuum gives
\(\langle(q_aK_{bcd})(x) R_{e\dot e}(y)\rangle=\langle K_{bcd}(x)(q_aR_{e\dot e})(y)\rangle\), since \(K\) is odd. The stabilizer of a nonzero Euclidean separation is the diagonal SU(2). Its spin content forbids the \(O\)-\(R\) two-point function (spin 2 versus \(0\oplus1\)) and \(K\)-\(\bar\Lambda\) two-point function (spin \(3/2\) versus \(1/2\)). Therefore (1) and Algebra (17) yield the exact mixed two-point identity
\[
\langle K_{bcd}(x) J_{e\dot e a}(y)\rangle
 = v\big(\epsilon_{ab}\langle U_{cd}(x)R_{e\dot e}(y)\rangle+
          \epsilon_{ac}\langle U_{bd}(x)R_{e\dot e}(y)\rangle+
          \epsilon_{ad}\langle U_{bc}(x)R_{e\dot e}(y)\rangle\big). \tag{4}
\]
The derivative-\(R\) tensor is nonzero at suitable separation by its free limit and covariance. Thus the trace-anomaly term in \(qR\) cancels from this test, and \(v\) can instead be extracted from a mixed \(K\)-supercurrent two-point function. Conservation does not force the latter to vanish: spin \((1,1/2)\) contains \(3/2\) under this stabilizer. More explicitly, the divergence in the \(y\) index of \(\langle R_\mu(x)R_\nu(y)\rangle\) is proportional to \((x-y)_\mu f(|x-y|)\) by rotation covariance. Its \(x\)-curl vanishes identically. Thus the right-hand side of (4) is compatible with conservation even without assuming \(R\) conserved. Current normalization and the anomaly coefficient alone do not determine \(v\). The existing current algebra on \(K\) relates it to additional unknown descendants and does not fix the ratio.

An additional concrete RG target: write the free coefficient amplitudes of the fixed physical \(K,O\) at scale \(q\) as \(k_q,o_q\), with chosen phases and their unique spin channels. Equation (1) plus Algebra (8) implies \(e^{-\mathrm i\vartheta_q}u o_q/k_q\to d_0\ne0\) with the current phase \(\vartheta_q\) of Algebra (7), so in particular the magnitude converges. The normalized \(O/o_q\) has action coefficient \(-w/(u o_q)\), asymptotically proportional to \(v/k_q\). Determining the spin-\(3/2\) marked transport (including possible logarithmic anomalous normalization) is thus enough to resolve the ultraviolet coefficient of this exact identity, rather than solving a generic weight-\(9/2\) map. No anomalous-dimension estimate sufficient to evaluate this ratio is assumed. If the two unique spin channels are multiplicatively re-normalized, \(O'=z_OO\), \(K'=z_KK\) with Ward-fixed \(R,J\), then \(u'=z_Ku/z_O\), \(v'=z_Kv\), hence \(\kappa'=z_O\kappa\) for \(\kappa=-4v\epsilon_{-+}/u\). This is an exact normalization covariance, not a renormalization-group estimate. A coupling-dependent finite multiplication can change whether a nonzero coefficient looks one-loop exact. Fix a physical normalization or compare invariant descendant norms; no intrinsic one-loop exactness follows just from choosing a convenient basis.

## 4. Potential extra channel and an exact topology-sensitive control

Before using the descendant relation, weight \(9/2\) gauge-invariant jet counting allows an additional cubic
\(C_{\alpha\beta\gamma}=\epsilon_{abc}\lambda^a_{(\alpha}\lambda^b_\beta\lambda^c_{\gamma)}\)
in \((3/2,0)\), charge \(+3\equiv-1\pmod4\). The finite bare polynomial \(C_{+++}=6\lambda_+^1\lambda_+^2\lambda_+^3\) does not vanish. The integer bare charge selection in a fixed index admits a topology-sensitive raw \(JO\bar C\) coefficient only at signed index \(-4\) in the convention of [Words (5)](overlap_occupied_words_dec24.md) **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**, after the specified contact subtraction; the ordinary trivial-index perturbative charge grading excludes that raw coefficient. Higher-mark index projection through renormalization is not established by the joint schedule. A raw nonzero topology-sensitive correlator does not demonstrate an independent \(C\) action: the derivative of \(J\) can itself have such a correlator. Equation (2), verified using lower weights only, is stronger than the bare symmetry count; it predicts that the exact action lies in the derivative line, even if such mixed correlations occur. No claim is made that the independently fitted cubic in the larger hierarchy is linearly independent from every interacting descendant.

A direct invariant check uses OS vectors \(b=[(\partial_+{}^{\dot\alpha}J_{+\dot\alpha+})(h)]\), \(z=q_-[O(h)]\). The exact Gram determinant \(\|b\|^2\|z\|^2-|\langle b,z\rangle|^2\) must vanish by (2). Use several separated spectra and profiles. Under a nondegenerate target basis \(W_j\), the projected residual is \(H-B^\dagger G_W^+B\) with \(B_{ji}=\langle W_j,Q O_i\rangle\), \(H_{ij}=\langle QO_i,QO_j\rangle\). This avoids declaring a new coefficient based on a mixed signal.

## 5. Numerical path that retains saturation

For even \(k\) ordered odd rows \(R_{\rm f}\) and skew \(A_{\rm f}=CD\) in the actual positive-exponent finite Majorana convention, use the unnormalized bordered Pfaffian
\[
 N_{R_{\rm f}}=(-1)^{k(k-1)/2}\operatorname{Pf}
 \begin{pmatrix}A_{\rm f}&R_{\rm f}^T\\-R_{\rm f}&0_k\end{pmatrix}.
\]
It is polynomial even when the empty coefficient vanishes. This follows by exterior expansion or skew minors; do not invert \(D\) or drop configurations of zero massless Pfaffian. For a strictly positive massive sampling bridge \(D_m=m I+(1-m)D\) on the admitted support, ratios of expectations of \(N_{R_{\rm f}}/\operatorname{Pf}(CD_m)\) and \(\operatorname{Pf}(CD)/\operatorname{Pf}(CD_m)\) recover the original massless measure exactly, with no change of physical mass. Positivity and full support of the sampler across disconnected index components must be checked. At each cutoff use the actual collar and fitted current \(S,T\) mixing/normalization and check separated exterior Ward defects and alternate shell profiles. Fixed-link algebra is not a gauge-averaged measurement. No nonperturbative coefficient has been computed here.

## Scope and validation

This proposition uses the previous construction's selected physical sector and analytic hypotheses. No new existence of an unrestricted continuum theory, global sector selection, equality of arbitrary independent source fits, full higher-dimensional operator/contact scheme, or change in any milestone is asserted. Equation (2) makes a direct and considerably cheaper exact coefficient problem from the user’s question. Internal algebraic and scientific checks are separate from external refereeing.
