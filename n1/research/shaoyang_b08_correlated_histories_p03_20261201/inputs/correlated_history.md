# Exact correlated-history denominator, without a fermionic probability law

Use `inputs/two_history.md` (3)–(4) literally. Write `a_i(U)=widehat c_i(U)` and `b_i(U)=widehat tau_i(U)` for the *complete unnormalized Berezin polynomials before gauge integration*. Let `W=exp(-beta A)`, `Zg=integral W dH`, and `q(dU)=W dH/Zg`. This is a positive **gauge-only auxiliary probability**; the full fermion minors remain in a,b. The physical vacuum is Z, not Zg. At fixed finite N all these gauge functions are bounded polynomials, so all following moments exist even at singular Wilson matrices.

For any joint probability pi on (U,V) whose two marginals are q, use the bilinear covariance `Cov_pi(f(U),g(V))=E_pi(fg)-E_q f E_q g`. This is bilinear, not sesquilinear when functions are complex. Direct expansion proves

    delta = (Zg/Z)^2 [ E_pi(a1(U)b2(V)-a2(U)b1(V))
                       - Cov_pi(a1(U),b2(V))
                       + Cov_pi(a2(U),b1(V)) ].                 (C1)

This is the original `delta=c1 tau2-c2 tau1`, not a new prescription. Reality is needed only after the original integrated readout. Taking a real part of the *whole* right side is allowed by the inherited reality theorem; taking separate real parts of factors is not. Pi can be strongly correlated. The physical determinant is unchanged because its covariance correction is exact. Independent replica integration is an exact representation of the products of amplitudes, not an independent-plaquette approximation; correlations *within* every complete replica are always retained.

## Common exterior, with all source dependence resampled

Disintegrate the actual q as `nu(dh) q_h(dx)` for an exterior h and the remaining links x. This exists on the compact finite lattice. No gauge fixing, conditional Pfaffian normalization or source deletion is required. Construct two full replicas `(h,x),(h,y)` with joint law `nu(dh)q_h(dx)q_h(dy)`. Define `A_i(h)=E_q[a_i|h]`, `B_i(h)=E_q[b_i|h]`. The complete fermion polynomial is evaluated separately on `(h,x)` and `(h,y)`; it is not frozen when x is resampled. Then (C1) becomes

    delta = (Zg/Z)^2 [ E_nu(A1 B2-A2 B1)
                       - Cov_nu(A1,B2)+Cov_nu(A2,B1) ].        (C2)

Thus conditional independence of interiors does **not** remove the common-exterior covariance. If an implementation also uses a correlated interior coupling, its conditional covariances must be added before applying (C2). The law of total covariance proves this by expanding `E(fg)` first conditionally and then over h. This remains true with mass-dependent kernels, since this note differentiates none of the measures.

For complex conditional amplitudes set `sigma_F^2=E|F-EF|^2`. Cauchy–Schwarz gives

    |Cov(A1,B2)-Cov(A2,B1)|
       <= sigma_A1 sigma_B2 + sigma_A2 sigma_B1 = R.           (C3)

All quantities in (C3) refer to the gauge-only nu and the full Berezin polynomials. There is no claim R is small. In particular a signed physical conditional variance cannot be substituted for it. If a validated calculation returns `|E(A1 B2-A2 B1)|>=M`, then

    |delta| >= (Zg/Z)^2 max(0,M-R).                           (C4)

An actual margin requires M>R. The factor `(Zg/Z)^2` must not be dropped or replaced by a source-free physical comparison. For the whole-configuration diagonal coupling, the same statements hold with A=a, B=b. The sharp fixture in `stress_tests.md` attains (C3), with original determinant zero and uncorrected shared-history value one. Therefore no universally smaller covariance allowance follows from these hypotheses.

This is a representation/certification theorem for the original coefficients, not a lower-bound supplier for them. It supplements, rather than modifies, `inputs/orbit_covariance.md` §4, where the sewn thermal norm and a conditional squared amplitude were already distinguished.
