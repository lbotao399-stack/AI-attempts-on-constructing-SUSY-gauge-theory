# DRED endpoint conversion of the helicity-two curvature square: a conditional two-loop compatibility

26 December UTC. Research only, not a continuum lattice matching theorem. This fills the previously identified finite operator conversion gap in overlap_np_transversity_ms_audit_dec26.md at the level of the *named collinear factorization prescription*. It is not a determination of the physical MOM coefficient or arbitrary Ward-restored DRED scheme.

## Primary sources and normalization
- Belitsky–Müller, Off-forward gluonometry, hep-ph/0005028 Eq(9),(10),(13); Belitsky–Freund–Müller hep-ph/0008005 Eq(41). Prior verified j=1 ordinary dimensional-regularized MS moment yields γ_O=6 C_A a_MS+16 C_A² a_MS²+…, where μ dO/dμ=−γ_O O and a=α_s/(4π)=g²/(16π²). One adjoint Majorana loop uses T_R n_D=C_A/2. O is the genuine helicity-two dimension-four local operator (Tr F_{++}F_{++}) modulo EOM/BRST, not the stress tensor.
- Vogelsang primary calculation, hep-ph/9805295, https://arxiv.org/pdf/hep-ph/9805295 §4 Eq(13),(14) and preceding/following paragraphs: for linear gluon polarization and quark transversity the O(ε) regular-x<1 splitting part is absent. The transformation to dimensional reduction therefore only needs the endpoint at x=1, explicitly citing his 1996 paper [12].
- Vogelsang, The spin-dependent two-loop splitting functions, hep-ph/9603366, https://arxiv.org/pdf/hep-ph/9603366 §3.1 Eq(40), §3.3 Eq(58),(60),(64). The δ(1−x) terms are the spin-independent virtual leg factors (see discussion at Eq(33) and around Eq(52)); his DRED conversion follows the prescription of matching the UV charge convention first with finite counterterms, then removing the factorization-scheme differences due to d-dimensional LO ε terms. Eq(58) endpoint ε coefficient C_A/6, Eq(60) z_gg endpoint −C_A/24. For helicity-two gluon there is no regular-x part of z_T, and the 1998 paper explicitly uses the same endpoint conversion. In this diagonal no-mixing physical channel, no commutator of splitting matrices contributes.
- Harlander–Kant–Mihaila–Steinhauser, hep-ph/0607240, https://arxiv.org/pdf/hep-ph/0607240 Eq(16), conventional a_DR=a_MS+(C_A/3)a_MS²+…. β_a=−6C_A a²−12 C_A²a³+… in both massless schemes.

## Exact finite factorization conversion

Use DGLAP d f/d ln μ²=(α_s/2π)P^(0)f+(α_s/2π)²P^(1)f+…. The moment γ_O corresponds to μ dO/dμ=−γ_O O=2·dO/d ln μ², so γ=−4a P^(0)−8a²P^(1)+… (conventions independently agree with Belitsky's γ expansion).

Vogelsang Eq(40), for a single diagonal channel, gives ΔP^(1)=−2β0 z. For the endpoint-only helicity-two conversion (z=-C_A\delta(1-x)/24), hence at j=1 ΔP^(1)=β0 C_A/12. In pure N=1 SYM β0=3C_A, so ΔP^(1)=C_A²/4. In the fixed matched charge convention the anomalous dimension therefore changes by −2 C_A² a².

Equivalently if f′=(1+(α_s/2π)Z_1)f then ΔP^(1)=−(β0/2)Z_1, hence Z_1=4 z=−C_A δ/6. The local Mellin operator factor in this named helicity-two factorization scheme is O′=(1−C_A a_MS/3)O_MS, c=−C_A/3, exactly the finite factor identified as required for cancellation in the previous RG audit.

After expressing this matched-charge DRED-factorized operator in the standard a_DR convention via a_MS=a_DR−(C_A/3)a_DR², its γ is

  γ_O^{DR,fact}=6 C_A a_DR+(16−2−2) C_A² a_DR²+O(a_DR³)
              =6 C_A a_DR+12 C_A² a_DR²+O(a_DR³).                 (1)

Be explicit about the two transformations: at fixed numerical MS-matched charge only the −2 from the operator conversion occurs, and γ'_1=14 C_A². The other −2 is solely reexpression in conventional DR charge. Do not count the charge conversion twice. The source's wording on matching UV conventions (hep-ph/9603366 §3.3) motivates this distinction. If a different implementation of DRED already absorbs a finite coupling redefinition into its printed splitting functions, the conversion must be rearranged to avoid double-counting; only the stated factorization-plus-charge prescription is asserted.

## Conditional relation to physical κ

In the exact curvature-square descendant identity q_-O=κ ∂J with fixed Ward-normalized Q,J, if κ≠0 and this same helicity-two operator normalization is used, d ln κ/d ln μ=−γ_O. Thus using (1)
 d ln(κ/g_DR²)/d ln μ=−γ_O^{DR,fact}−β_a/a=O(a_DR³).
 The relative order-a_DR correction to κ/g_DR² is therefore zero in the stated factorization scheme, provided that physical q,J have zero anomalous dimensions in it and the lattice-to-local operator matching picks precisely that finite composite normalization, not an additional restoration counterterm. This is a **two-loop compatibility**, not an all-order protection theorem. Ordinary MS had a relative c1=+2C_A/3 with un-restored composite; the difference illustrates scheme covariance, not a contradiction.
 
In the actual reconstructed continuum sector, the proposed compact trace Ward initial coefficient and MOM Gram ratio are fixed physical observables. To compare with (1) requires matching to the indicated collinear/local helicity-two operator, possible evanescent and finite Ward-restoration terms, and physical coupling calibration. In pure gauge helicity 2 there is no other physical dimension-four operator but uniqueness does not forbid a finite scalar renormalization or an evanescent prescription. The available exact DRED endpoint transformation is stronger than the earlier unknown c; it removes that gap only in the named factorization prescription, not automatically in the physical MOM. No nonperturbative or canonical score claim.
