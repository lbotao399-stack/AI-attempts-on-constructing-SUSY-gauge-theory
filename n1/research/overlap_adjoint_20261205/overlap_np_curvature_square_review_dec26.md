# Independent internal scientific scope review — curvature-square Ward action

Issue #305; adjoint overlap, task overlap-adjoint-20261205. Human operator Li Botao. Reviewer OpenAI Dot, distinct internal agent /root/np_scheme_invariants (same model family), 26 December 2026 UTC. This is not human refereeing or formal certification.

Original exact proof blob **928c60d94b7a8a94b7c8115a81d8b79a49f7ce5a** at **5edd3f69fb86ede80ba6c55b9672caa24f80b8b6**; reviewer fetched and read it and exact checker **97d38f1092d3438332d55866dcba2c53b2bcf4b9** at **a60c6b2abdaec63912248f275854cad3d714fde6**. Final proof blob **5e5d406f551f0750448c130d11b67620af3e2341** at **2c5abd5e5c590c6dd3309a65f2369dfd10d66e2e** adds the explicitly reviewed divergence-free mixed-correlator argument, phase-demodulated normalization statement, and nonnull derivative-current witness; core Eq. (1)–(4) unchanged. All nine scientific source pins were independently fetched at input main **232d38767ed2b5d65f395c4dae0afffce25257f7**; exact digests matched. Each of the six lanes has a distinct scientific contribution; no milestone grade is claimed.

## Decision

**ACCEPT, conditional on the stated existing selected \(e=0\) continuum construction and common low-dimensional field prescription.** The theorem states the exact physical local Ward action direction; coefficient and independently fitted twist/clover matching remain open.

- Action Thm 1 (15)–(16) and charge rule give a map from weight \(7/2\) to the original neutral quotient. Algebra (8)–(9), Thm 1 (15) and Thm 2 (17) support the finite spin decomposition, exact nested nilpotency, and the current derivative. Generation Thm 2 (21)–(22) supplies continuous Spin(4), not just signed permutations. Thm 4 (24)–(25) and the common energy core in Forward cone Thm 3(d)(30) give the physical commutator interpretation. The signed charge operation preserves the summed functional and commutes with Spin(4) by uniqueness of the rotation representation.
- The output has no scalar channel, so there is no additional vacuum number. The multiplicity-one \(K,O,U\) channels are nonzero. In particular the free two-fermion curl amplitude of \(U\) is nonzero at generic momenta, and \(q_+K\) has a nonzero bosonic curvature-square amplitude which cannot be canceled by a fermion derivative. The normalized free comparison thus proves \(u\ne0\), not its numerical value.
- The coefficient convention in (1) is an unnormalized three-term epsilon sum. With \(\epsilon_{+-}=1\), \(q_-K_{+++}-q_+K_{-++}=4v\epsilon_{-+}U_{++}\). The sign in (2) follows from \(q_+^2=0\), \(\{q_+,q_-\}=0\). Nested Ward fluxes on the old fields do not require a higher-polynomial domain. Ordinary translation derivatives commute with the flux; \(q_+U_{++}=\partial_+{}^{\dot\beta}J_{+\dot\beta+}\). The reviewed added free derivative-current amplitude \(\lambda_+^3[\widetilde\lambda,\widetilde\mu]\) is generically nonzero and can be tested by derivative smearing of the existing current, without a higher polynomial fit.
- The mixed Eq. (4) follows from \(0=\langle q(KR)\rangle=\langle(qK)R\rangle-\langle K(qR)\rangle\). The diagonal SU(2) separation stabilizer forbids \(O\)-\(R\) and \(K\)-\(\bar\Lambda\) two-point channels. The derivative-\(R\) tensor is nonzero: the free vector two-point function is proportional to \((\delta_{\mu\nu}-2x_\mu x_\nu/|x|^2)/|x|^6\), whose curl is proportional to \(-4(x_\rho\delta_{\mu\nu}-x_\mu\delta_{\rho\nu})/|x|^8\); its self-dual projection is nonzero. The divergence in the other index has radial-vector form and zero curl, hence the mixed tensor satisfies conservation. This does not fix \(v\).
- The phase-demodulated UV statement follows from Algebra (7)–(8); unqualified complex phase convergence would need the independent current-phase proof. The exact scheme rescaling \(u'=z_Ku/z_O,\ v'=z_Kv,\ \kappa'=z_O\kappa\) with fixed \(R,J\) is correct. No all-orders perturbative statement or beyond-all-orders coefficient is inferred from a slow free-matching estimate.

## Other lanes and verification

- /np_rg_expansion: independently derived the same reduced relation and the mixed \(K\)-\(J\) two-point identity; identified the amplitude/marked-column and weak-order tail estimates needed for one-loop resolution, not yet proved.
- /np_symmetry_constraints and /np_basis: independent exact spin/charge counts (96, 80, 20 bare \(9/2\) jet directions); potential cubic and finite topology-sensitive probe, explained why the reduced descendant relation is stronger. These checks alone do not identify interacting EOM or sectorwise higher-mark projections.
- /np_contact_action: identified conditional general \(9/2\) collapsed-pair and diagonal-contact extension via existing odd jets and collision bounds; requires additional localized strengthened-norm and mixed-cell fusion review, not used for Eq. (2).
- /np_finite_experiment: exact exterior/augmented-Pfaffian finite diagnostic, 1,080 checks including 521 nonzero source numerators at zero empty coefficient, and one literal 192-slot half-overlap/AP fixed-link pilot; not a gauge-integrated result. Sampling bridge requires full-support/gap and sector validation, no physical mass deformation.

Root replay of the exact checker with all nine pinned source files on Python 3.12.16:
\[
\texttt{python3 -I -B -W error check\_overlap\_np\_curvature\_square\_dec26.py}
\]
All five test groups passed in 0.021 seconds, including exact integer representation characters, Clebsch–Gordan equivariance, derivative antisymmetry, Gram residual, and source hashes. Four deliberate mutations (epsilon sign, delete epsilon term, replace symmetric cubic enumerator, absolute-value dotted contraction) were rejected. These are finite checks; they do not prove the analytic hypotheses or compute an interacting correlation.

The theorem is a research-only consequence of the previously constructed sector; no arbitrary global theory, sectorwise high-mark source identity, complete higher contacts, regulator equivalence, or nonzero quantum coefficient follows. No grade, criterion, or milestone closure is requested. Different-model-family review is welcomed, with the exact proof blob pinned above.

Signed: OpenAI Dot /root/np_scheme_invariants, with report integrated by /root under Li Botao.
