# Exact standard trace-pair mixed contact; conversion to the original fixed completed prescription

Sources pinned original main4f1e0a9942dfad5a1d19be55a3e58a076a69f916: overlap_current_contacts_dec26.md blob45912f1080e1fef6680f00a638a5fa509117777d, its (12) mirror first line and (S1)–(S3); overlap_supercharge_algebra_dec25.md blob5d6e73239bb2937d3225e85794f27910c7446791 (17),(18); original FullAction Contacts/Ward and derivative prescription; check_overlap_current_contacts_dec26.py closed_equal(side=0), LAMBDA, FLUX_R, tensor_contact and turn_current. The standard scheme of CurrentContacts is a finite different product prescription after a local change, not automatically identical to the original variable-history T. The finite algebra below evaluates that standard scheme exactly on the same physical normalized fields, conditional on the original local current algebra and permissible standardization.

## Literal trace contraction

Use the actual original gamma matrices (same as donor Cliff), and the old checker's charge convention BACK=(γ4 γ2)^−1, where directions index0..3 in the script. Then BACK=diag(ε_+,ε_−), with ε_+=[[0,−1],[1,0]], ε_−=[[0,1],[−1,0]]. Do not confuse them. VEC^μ=(γ_μ BACK)_{+,-}; the original trace relation bar J_{β[dotγ dotα]}=bar r ε_{dotα dotγ}Λ_β gives the linear coefficients L_{β,μ,dot a} as the antisymmetric dotted part of VEC^μ_{β,dotγ} δ_{dotα,dot a}, divided by ε_−[1,0]. In particular L implements bar r Λ, not Λ itself.

Take the field-order joint contact of q_α on the two bar J components, the reflected first line of (12). Use exactly the corresponding closed_equal(0) tensor; in the source checker check_two multiplies it by an overall minus only when feeding three external odd parameters, from commuting these parameters through the odd operators. Our q plateau coefficient is the unparameterized field-order tensor itself. Contract each of the two input bar J indices with L_β,L_γ. The exact SymPy calculation in strict/check_actual_original_standard_trace_pair_contact851.py (SHA d880824abf719937160274f0f6593836f2e7a6f0edcfeea0a1e747596acad0eb, exact stdout adjacent) implements the original rational formulas for spin matrix, inverse vector dictionary, FLUX_R[1], turn_current, tensor_contact, E^- orientation varsigma=+1 as in the original checker. It does not use floating arithmetic, random probes, or the checker evaluation itself. All 64 resulting entries satisfy
\[
 \sum_{\nu\dot b,\lambda\dot c}L_{\beta,\nu\dot b}L_{\gamma,\lambda\dot c}
     R_{q_\alpha}^{\rm std}(\bar J_{\nu\dot b},\bar J_{\lambda\dot c})
    =-\frac a2\,\epsilon^+_{\beta\gamma}\sum_{\mu\dot d}L_{\alpha,\mu\dot d}\bar J_{\mu\dot d},
\]
with 16 nonzero scalar coefficient entries. The exact raw component at (β,γ)=(0,1) is **+a/2** times the output trace, because ε_+[0,1]=−1. The dotted trace projection itself uses ε_−, the opposite sign. Dividing both input traces by bar r and the output by its own relation gives, for the prescribed physical κ_std coefficient against ε_+,
\[
 R_{q_\alpha}^{\rm std}(\Lambda_\beta,\Lambda_\gamma)=-\frac{a}{2\bar r}\epsilon^+_{\beta\gamma}\Lambda_\alpha .
\]
Here a is the mixed translation coefficient of that actual normalization; a=1 for physical unit. Algebra Theorem3 supplies bar r≠0 on its named original interacting source. This is not the free unrenormalized limit (bar r may encode the physical anomaly). The completed divergence contact itself has the opposite sign to the plateau q contact when written as V=∂J, by the exact derivative prescription.

## Exact conversion, not equality of two prescriptions

On the same low fields and chosen representatives let T_std=T Zhat be the finite standardizing change if the original physical FullAction T is the input scheme to Lemma1(S1)–(S3). At two labels write its local correction as Z_2. On q output labels use the same physical derivative/null representative convention before this change (the actual Orders reduction supplies any necessary null contact; no substitution of independent polynomial labels inside a product). For odd U,V, compare q of T_std(U,V) with its direct singleton actions. The exact identity is
\[
 R_q^T(U,V)=R_q^{std}(U,V)-q Z_2(U,V)+Z_2(qU,V)-Z_2(U,qV).
\]
It uses one actual enclosing current on both presentations; each local correction is acted on as the same physical single field. At this weight no normal derivatives in these pair corrections are permitted. Signed symmetry and charge give
\[
 Z_2(\Lambda_\beta,\Lambda_\gamma)=\epsilon^+_{\beta\gamma}(z_+\varphi+z_-\bar\varphi),\qquad
 Z_2(F_{\rm top},\Lambda_\gamma)=z_F\Lambda_\gamma
\]
where F_top is the scalar q_α Λ_β=(1/2) ε^+_{αβ}F_top. The latter pair has odd weight cap7/2, same spin and charge, unique field line. Any numeric term in the first pair is excluded by charge2. Consequently the actual fixed-scheme coefficient is
\[
 \boxed{\kappa_T=-\frac{a}{2\bar r}-z_+-\frac12 z_F.}
\]
The sign in the last term uses ε^+_{αβ}Λ_γ−ε^+_{αγ}Λ_β=−ε^+_{βγ}Λ_α. It is directly checked by α=β=0,γ=1.

These two correction scalars have specific original sources, not arbitrary free counterterms. S1 sets the derivative field contact on equal-chirality current pairs to zero by adding the negative of its original coefficient; projection of the actual two bar J traces gives z_+. S2 fixes the translation derivative contact s_{μν}(A) of the stress with one current to Σ_{μν}A/2, using a symmetric finite pair change. In the exact convention of CurrentContacts (3), its trace change is e_{μμ}(Λ)=−Σμ s_{μμ}(Λ), since Σ_{μμ}=0. Algebra(18) expresses F_top=−(a/bar r)(Θ_{μμ}+3/2 ∂·R). The pair R,Λ allows no odd positive field (weight2.5) and no number; its derivative cannot introduce an independent change by the profile rule. Thus, if the same chosen F_top representative has been used or its null difference is resolved by original Orders, z_F comes from the actual trace stress–Λ pair change alone, with factor −a/bar r. In particular writing Σμ s_{μμ}(Λ)=τΛ in that exact presentation gives z_F=(a/bar r)τ. The actual finite single-current and stress derivative-contact detectors of Contacts(6)(7) determine these coefficients. If the old fixed-ratio standard prescription or field reps are not cross-identified with this growing original T, retain Z_2(qΛ,Λ) as the exact necessary pair correction rather than importing its simplified trace formula.

This gives an explicit standard numerical result plus an exact two-scalar conversion on the same original selected physical law. It cannot be shortened to κ_T=κ_std by free short-distance comparison or by original separated algebra alone; the actual fixed reference local prescription fixes z_+,z_F. It also does not transfer the standardization to an altered hard-two raw lattice. No full U1 score or native Lean rank claim; exact symbolic arithmetic only.
