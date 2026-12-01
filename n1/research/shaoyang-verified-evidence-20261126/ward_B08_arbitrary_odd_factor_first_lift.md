# Arbitrary odd native factor: exact bare Wilson–Majorana lift, but not at the whole negative mass cap

Use [aac65b7e original Wilson fine gap and physical normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/fine/gap_and_locality.md#L12-L157) as the ratio-three check, and [original October Calendar Fits.logCost](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean#L97-L118) for independent native constraints.

Fix an odd integer L>1, N=Ln, disjoint L⁴-site cells, a root and one fixed directed orthogonal rectilinear path per site entirely within its own cell (each at most 4(L−1) links). Q transports the original spinors to the root with coefficient L^(-2) at each fine endpoint. Disjoint supports and unitary real adjoint paths give QQ†=1 and charge compatibility. Periodic space and the original temporal spin signs apply on the cover; increasing a coarse time index by n moves every fine endpoint by N, giving the **same antiperiodic sign**, and no central fundamental gauge signs are inserted in adjoint transports. A real coordinate cut within a centered cube requires its original crossed spin signs, or equivalently site-sign conjugation of every source label when moving the seam between cells.

For each cell the transported arithmetic variance is no greater than its deviation from the designated root. Cauchy–Schwarz along each path and the bound of at most L⁴ uses of any edge give

    ||ψ||² ≤ 4(L−1)L⁴ Σ_μ ||(T_μ−1)ψ||² + ||Qψ||².

Thus G_f=(D_W+Q†Q)^(-1) has a uniform all-compact gap at least m+κ_L, κ_L=1/[8(L−1)L⁴], whenever m>−κ_L. In particular |m|≤κ_L/2 supplies guaranteed gap κ_L/2 and charge Pfaffian sign positivity via the original increasing-mass/contraction homotopy. Although the bound is independent of n and all fine links, it deteriorates as Θ(L^−5). It reproduces exactly the original κ_3=1/1296 and m≥−1/2592. Nonnegative m in the original mass window still satisfies this bare gap bound for every fixed L; this is not native Calendar admission. The lower absolute scalar floor is L^(-6V_c)(m+κ_L)^(6V), not a useful global uniform normalization.

The actual dimensionless physical coarse mean is L^(3/2) times the simple physical cell average, i.e. Qψ/√L, since L^(3/2)/L⁴ = L^(-2)/√L. Relative to the oriented coarse measure d_Cχ, the normalized Gaussian kernel is

    L^(-6V_c) exp[−(L/2)(χ−Qψ/√L)^T C (χ−Qψ/√L)].

Integrating χ gives 1, and expanding the kernel adds exactly Q†Q, not L Q†Q. The exact complete lift with all original source labels η and row F is

    L^(-6V_c) Pf(C(D_W+Q†Q))/Pf(C)
      × exp[−χ^T C D'_L χ/2
             +√L η^T F G_f Q† χ
             −η^T F G_f C^(-1) F^T η/2],
    D'_L = L(1−QG_f Q†).

All finite Berezin degrees and transported rows are literal; the formula is not a Hubbard–Stratonovich rescaling of the physical D_W. If an actual independent tagged gauge StepData is supplied on the same geometry, its normalized gauge kernel multiplies this expression on the same fine lattice and does not replace Q. No large-L signed retained positivity or history admission follows. For example exact Schur inverse still gives D'_L^(-1)=L^(-1)(1+QD_W^(-1)Q†) when invertible.

## Why the native mass mismatch is real, not only a loose constant

The [strict source audit](ward_B08_native_logcost_ratio_obstruction.md) of Fits.logCost gives log L>J_in² log 2. With J_in≥4 this forces odd L≥65537 (hence forbids L=3 at every period under those source hypotheses). The exact bare first-lift formula can be built on those large-factor lattices in the positive/gapped small mass region above, while n and full Fits still need separate supply.

At the negative endpoint m=−1/2592, no all-compact **positive Hermitian-part gap** is possible for this literal Q once L≥257. Indeed take U=I and a fine plane wave with one spatial momentum 2π/L, AP temporal momentum π/N and the other momenta zero. The full uniform cell sum vanishes exactly by the spatial geometric series, hence Qψ=0, independent of the chosen internal path at U=I. The Hermitian Wilson eigenvalue is

    −1/2592 + (1−cos(2π/L)) + (1−cos(π/N))
      ≤ −1/2592 + (5π²)/(2L²) < 0   (N≥L≥257).

The strict inequality follows already from π²<10 and 257²>25·2592. This is an explicit original thermal counterexample to the all-cap accretive argument for every prospective large native L; it is **not** a singularity of D_W+Q†Q or a negative lifted Pfaffian (the sine derivative can remain nonzero). No alternative all-cap singular gap and homotopy have been proved here.

Thus actual native ratios can be given an exact bare fermion definition and all-compact **positive** first-lift domain near m=0, but neither the whole original negative mass cap nor the expected physical t≈g² running trajectory is supplied. Their compatibility would require an actual L-dependent mass window along the fitted Calendar or an alternative signed spectral/coercive estimate; the large geometry alone cannot justify either. 
