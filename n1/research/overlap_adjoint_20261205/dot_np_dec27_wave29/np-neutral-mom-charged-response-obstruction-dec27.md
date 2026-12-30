# Neutral physical MOM coefficient: exact charged-source response and NP obstruction

Research-only. Inputs #946 conditional local curvature-square identity q_-O=κD and mixed reader κ=−4C/(3u D_R), #953 normalization and common selected physical hierarchy, exact centered chirality/topology in measure_and_chiral.md blob 1fd51842e3580d4434ec28a75565c891257b1d13, smooth_index_bridge.md c8f58df9632f992f9c1404a3302be2ca14ce7ca6, quantitative_normalization.md 1c0b440b9dcc571ae4941fc828af3ff8a3554c9d. Use established finite-regulator strict minimal-index saturation in np-index-four-minimal-kernel-dec27.md, and projected anomaly reader in np-one-loop-protection-anomaly-test-dec27.md. No grade, repo write, interacting integral, or physical NP coefficient claim.

## 1. Neutrality forbids net-index sectors at zero mass, not neutral nonperturbative effects

At fixed finite all-axis-AP massless SU2 regulator, use centered chiral spin letters and a genuinely charge-zero observable A (ordinary integer centered charge, not merely zero mod4). The overlap axial change of variables by angle α has field phase exp(iq_A α), Majorana measure index phase exp(±iν α), with ν=4n in ordinary SU2 bundle. Fix whichever sign is used for the index orientation. Introduce independent centered chiral bilinear source coefficients t_+,t_- (charges ±2) with exact additive source realization, and θ Fourier label e^{inθ}. Every coefficient with k_+,k_- insertions vanishes in sector n unless q_A+2(k_+−k_-)=±4n. This follows from the unrestricted axial change of variables on that fixed gauge field and the centered composite fields; it is stronger than global Z4. Raw uncentered overlap fields with contact contractions cannot simply be assigned these charges. Use precisely centered marks as in the topology supplier, and retain full source ordering. For centered charge zero A, at t=0 only n=0 contributes, exactly. Consequently every normalized neutral observable, and every ratio built from them, is θ-independent at finite massless cutoff. This survives any fixed-box then selected four-space limit of those same readers (fixed phase conventions and vacuum choice inherited from the regulator). No conclusion for arbitrary uncalibrated vacuum branches is assumed.

Under t_+=t_-=m, nonzero n first appears at degree m^{2|n|}. For n=±1 minimal m² sector saturation is possible and the partition coefficient is strictly positive by the constructive minimal four-zero-mode theorem. The θ-neutral n=0 sector contains all perturbative configurations but also any high-action index-zero configurations. Neither Z4 nor index selection says how that sector's interacting integral depends on the coupling. In particular the exclusion of a single instanton Fourier harmonic at zero mass is not absence of all beyond-all-orders terms. Net-index-zero multi-instanton configurations, infrared dimensional transmutation and any non-topological mechanisms are not excluded by the charge rule. This statement does not prove such terms exist in the physical coefficient.

## 2. Exact first topological harmonic of any neutral normalized response

Define finite-cutoff signed source-polynomial numerator N_{A,n}(m) and denominator Z_n(m) in sector ν=4n, with fixed bare/marked neutral reader A independent of m and independent of θ. For source-defined readers use a common prescribed analytic continuation of the marks with respect to m and the same integer-charge decomposition, not arbitrary m-dependent finite renormalizations. Write
  Z0=Z_0(0)>0,
  A0=N_{A,0}(0)/Z0,
  T_n=[m²] Z_n(m)/Z0>0 (n=±1),
  A_{n,sat}=([m²]N_{A,n}(m))/([m²]Z_n(m)).
Strict T_n holds at sufficiently fine N by minimal kernel theorem. A_sat is an exact signed/complex saturated response ratio, not assumed positive even for a norm reader. Contact/saturation of insertion with extra spin factors is included in N_{A,n}, and cannot be replaced by merely evaluating A in a pure gauge saddle.

For the normalized observable
  A(θ,m)= Σ_n e^{inθ} N_{A,n}(m) / Σ_n e^{inθ} Z_n(m),
in a neighborhood of m=0 at fixed cutoff, the first topological harmonic is exactly
  [m² e^{inθ}] A(θ,m) = T_n (A_{n,sat}−A0), n=±1.
Proof: neutral integer charge excludes all linear coefficients and any nonzero sector at m=0. Expand numerator and denominator to order2. n=0 may also have m² but is θ-independent; |n|≥2 first occurs at order4. This formula requires the same actual finite-volume measure and the same mass marks, no perturbation series.

For a smooth monomial ratio R=const×∏ A_j^{p_j}, on a continuous branch with all A_j,0 nonzero, relative first harmonic is
 [m² e^{inθ}]R/R0 = T_n Σ_j p_j(A_{j,n,sat}/A_{j,0}−1).
This supplies an exact finite-cutoff cancellation criterion. Even strictly positive T_n places no nonzero lower bound on the bracket. If all normalized saturated ratios coincide with neutral values, the bracket vanishes, and no symmetry forbids this. Nor does charge require equality. A nonzero bracket therefore requires independent neutral marked response data, not only topological susceptibility.

At fixed N, −lim_{β→∞} β^−1 log T_n=E_{n,N}>0 by previous proof. This is a genuine exponentially flat *mass-response prefactor*. Without estimates on the signed A_{n,sat} ratio and on A0, it gives no exponential asymptotic coefficient or even an upper bound of that rate for the bracket's product. No interchange with β_N~log(1/a_N) or physical continuum normalization.

## 3. Apply to normalized physical action diagnostic

Use the common massless continuum physical Ward q, and raw neutral norm G=〈O† O〉 in a fixed separated reflection profile. Fix G_* equal to the chosen positive free profile norm. O_MOM=√(G_*/G)O at each physical scale in this convention. To determine u independently, use P=〈(q_+K) O†〉 with the matching shell profile (spin Clebsch and contact subtraction as in #946). In the extremal projection q_+K=u_raw O, so P=u_raw G, and u_MOM=P/√(G G_*). With C=<KJ> and D_R=<U R>, both selected neutral mixed readers, the exact curvature-square coefficient is
  κ_MOM=−4 C √(G G_*)/(3 P D_R),
conditional on actual shell identity, phase, separation and nonzero denominators. Independent calibration defines physical g_R without using this ratio. At finite cutoff form the same ratio of actual common marked insertion polynomials and separated norm readouts (retain their fixed massless coefficients); no exact SUSY identity assumed away from m=0, and no assumption the finite bare shell already equals the continuum Ward action. Application of §2 gives:
 [m² e^{inθ}] κ_diagnostic / κ_diagnostic(0)
 = T_n [ C_sat/C_0 + (G_sat/G_0)/2 − P_sat/P_0 − D_sat/D_0 + 1/2 ].
The +1/2 is from normalization by the partition function in each reader, since exponents sum to −1/2. It must not be deleted by erroneously using unnormalized expectation as a MOM norm. The independent physical g_R remains fixed at its massless calibration; retuning at nonzero m would add a separate known coupling-response derivative.

An alternative normalization-invariant diagnostic I=r〈B†B〉/〈O†O〉 with B the fixed massless qO mark is even simpler:
 [m² e^{inθ}]I/I_0 = T_n [Bnorm_sat/Bnorm_0 − G_sat/G_0].
Here partition cancels exactly. A nonzero harmonic distinguishes a topological mass-response effect in an observable built from the *same* massless physical variation; it is not itself a discrepancy in κ at zero mass.

If continuum analogues are sought, first establish uniform convergence of the marked derivative coefficients for fixed physical source normalization t_± and separations, with actual sector saturation or direct mass differentiation (no unrelated global susceptibility substitution). For a nonzero physical harmonic require nonzero limiting T after physical dimensional normalization times nonzero relative bracket, not separate strict finite regulator positivity. The existing positive local displacement saturation criterion and IPR bound control only charged bilinear pair transfer; they do not control these mixed neutral responses.

## 4. Why anomaly multiplet does not resolve cancellation or one-loop protection

The exact FZ scalar anomaly constrains the divergence of R and gamma trace of J; the extremal KJ is the independent transverse spin-3/2 polarization and O spin(2,0). The general FZ two-point parametrization (primary arXiv:1310.6897 Eqs 2.8, 2.13 and 2.15, reviewed in np-anomaly-multiplet-dec27.md) leaves a transverse form factor independent of the longitudinal anomaly function, even under all SUSY Ward relations. Therefore these equations cannot determine the saturated transverse brackets above, nor the normalized neutral n=0 amplitude. Adler–Bardeen fixes the integrated topological anomaly, not the transverse form factor. Exact NSVZ relates specific coupling beta to scalar action insertion (arXiv:hep-th/9707133 Eq2.9–2.12, arXiv:1202.1514 Eq33–40); under physical conformal trace-reader identity the required one-loop protection is an independent normalized response condition H=8(1−C_A g_c²/(8π²)) in the declared NSVZ normalization, not an implied identity. A physically fixed MOM O and coupling remove the finite scheme-redefinition loophole, but do not create the missing dynamical relation.

Hence rigorous constraints: θ independence of the selected neutral massless family, first charged harmonic at order m² with an exact saturated response criterion, and no generic one-loop-protection implication from the available identities. Neither nonzero nor zero genuine flat massless correction follows. To test massless flatness itself, compare two independently defined exact same-scale MOM readers (or one exact reader versus a specified resummation) with a nonzero residual proven o(g_R^M) for all M, as in np-beyond-all-orders-reader-dec27.md. Known one-loop holomorphic calculation and charged-sector positivity do not meet that criterion.