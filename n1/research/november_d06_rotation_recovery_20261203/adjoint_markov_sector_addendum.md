# R104: actual constrained adjoint Markov factorization with held period carriers

Original Wilson–Majorana D06 Issue #300/PR #303, parent 921f48a9baf19fdf102794e6c7f56e07a4db581c; native Dot root, human Renko6626. Use the reviewed local_center_decoder_six_addendum.md and adjoint_conditioned_law_addendum.md, exact positive ν_G with local action L_dec, local hard constraints and six periods. This is an exact factorization of that *conditioned* adjoint law, with a quantified original-law error. No smallness of the retained adjoint conditional scores.

## 1. Finite-range interactions plus the six global tests

Choose once and for all arbitrary Borel individual link lifts from SO(3) to SU(2). A local decoder target sign b_p is then a measurable function of a fixed-radius adjoint guard (including these local lifts). The first two checks of the parent §2 and cube closure are finite-range indicator factors. Multiply those factors by exp(L_dec) relative to product adjoint Haar. The only remaining constraints in the explicit normalized density are the six indicators imposing zero sums of b_p on a selected coordinate two-torus for each axis pair. The representative two-tori may be chosen arbitrarily before conditioning: on closed b all parallel periods are equal. The selection of fixed individual lifts affects the local signs but not admissibility.

Take any deterministic collection of held adjoint variables Y such that:
(i) all complete local factor read sets touch at most one component of the complement after removing Y, and
(ii) each of the six chosen period sums reads only Y (it suffices to hold the full guards of their faces).
At fixed Y the period indicators are constants and every remaining factor lies in one component plus Y. Therefore integration with product Haar splits among the components, including the local hard constraints. There is no need for a strictly positive density on all held configurations: the conditional denominator is positive for ν_G-almost every Y, and factorization follows there from Fubini. The held data may have many deterministic constraints. This proves exact conditional independence of the complementary component fields under ν_G. This is not independence under unrestricted SO(3) Gibbs measure or under the signed original law.

## 2. Physical two-slab and grid versions

For the two symmetric collars S of R103, widen their thickness to dominate both full compressed F_r read radius R and the fixed local decoder/constraint range. Keep all adjoint links in the collars. Hold additionally all adjoints in fixed guards of six coordinate two-tori: spatial two-tori may lie in a collar; for the three mixed time-spatial periods take straight spatial reference winding loops swept through the full temporal circle at fixed other spatial coordinates. Include reflected period carriers if reflection equivariance is desired. These additional ribbons read O(N²) links up to a fixed factor and, together with the complete collars, remain O(R N³+N²). The complementary two bulks then satisfy (i) and (ii). A source on either remote sheet may read some held ribbons, but its entire complete read lies in that component plus Y. Thus for centered F of the R103 packet and θF, now centered under ν_G,

    Cov_{ν_G}(F,θF)
       = E_{ν_G}[ E_{ν_G}(F|Y) E_{ν_G}(θF|Y) ].        (1)

For reflection-stable Y this equals the difference of the squared even and odd marginal score norms, by the same exact orthogonal parity identity as R103. Since G and the hard constraints are gauge-only and mass-independent, each conditional expectation is a genuine normalized marginal derivative under mass perturbation of its region/profile. This is the true adjoint *marginal* on Y in ν_G, not E(E(F|S)|Y) for incompatible projection fields. No identification of these different projections in μ_r is needed.

Using (1) of adjoint_conditioned_law_addendum, the true original physical compensated band at b~a^-1 agrees with b times (1) up to
     
    O(b poly(β) N³ V e^(-6β))+sp,

because a normalized spatial plane-wave sheet has sup O(polyβ N^{3/2}) and covariance TV uses its squared sup. Its physical a^-2 price is paid for K<12/5 fixed P and K<48/17 joint N^-1=36a² (the latter exponent is 24/K−(7+3/2)=24/K−17/2). For K=1 both are negligible. This is an original band comparison to the temporarily conditioned law, not a transfer spectrum of ν_G. For the site-pair signed angular test H3, each source has sup polyβ, so the previous a^-6 V e^-6β price applies, K<12/5 fixed or K<24/7 joint. Each pair can choose its own axis and midpoint collars/ribbons as in R103. No uniform full-band momentum bound or signed angular cancellation follows from conditional factorization.

Alternatively partition each coordinate into consecutive fine intervals of macroscopic side ℓ≫R, and hold all links in strips of width C R at the cut hyperplanes as in R88/R86. All six coordinate two-tori can be taken through a fixed held cut coordinate in one of their transverse axes (in fact use cuts in both transverse coordinates). Their full fixed guards are contained in the held strips. Hence there is exact conditional independence of **all** complementary rectangular four-cells under ν_G given those adjoint strips, with no additional long ribbon cost. This supplies a genuine local-adjoint block conditional setup for further analysis, while retaining exact original lift-sector restrictions. It does not supply any interior conditional MGF, convexity, or mixing estimate.

No Codex, score or route change. All conditional statements here refer to the constrained law (not to an unconditional decoded SO(3) ensemble); all original physical comparisons use true signed/compressed restoration at polynomial prices plus (1) of the parent. D06's actual neutral retained covariance still open.
