# C14 original thermal electric flux: exact twisted weights and limited comparisons

Scope: finite original unfluxed spatial torus, temporal antiperiodic adjoint Majorana matter, thermal transfer and mass m=−t in 0≤t≤1/2592. Original compact Wilson convention is exp[−βΣ(1−ReTr U_p/2)], β=4/g². This is not a claim of a confining electric-flux gap.

## Original Fourier inversion and the twist sheet

Write G={0,1}³ for the spatial center-cut transformations C_a in [the prior sector decomposition](c14_spatial_pressure_center_sector_obstruction.md). Let

    W_a(t)=Tr(C_a T_t^N),  R_a(t)=W_a(t)/W_0(t).
    Z_ω(t)=2^(−3) Σ_a χ_ω(a) W_a(t),  π_ω=Z_ω/W_0.

This is the exact projector identity on the Gauss-invariant space. W_0 is the original signed physical partition; W_a need not itself be a positive trace just because T is positive. In the original coherent/Haar path integral for W_a, close the gauge seam with C_a, keeping the adjoint fermion seam antiperiodic: center multiplication is exactly invisible in the adjoint hopping, and the coherent overlap is unchanged. Close the integrals instead with periodic gauge coordinates and move the twist into the Wilson temporal plaquettes crossing that seam and each selected spatial cut. The resulting sheet Σ_a contains |a|N² distinct plaquettes. On this **same compact integration domain**, the only change is ReTr U_p→−ReTr U_p on Σ_a:

    W_a(t)=∫ dU exp(−β S_g(U)) P_(−t)(U)
               exp[−β Σ_(p∈Σ_a) ReTr U_p].

Local gauge projection can be retained when deriving this identity by the original temporal-gauge trace; restoring the temporal closing link restores the same Haar normalization on either sheet. There is no new Grassmann-sector choice, nor any determinant absolute value. Distinct sheets for different selected spatial directions have distinct plaquette orientations. Shifting a sheet by a coboundary is a change of center-link variables.

At t=0, Pfaffian P_0 is pointwise nonnegative: at m>0 the Hermitian part of D_W is positive and the charge-normalized Pf has positive orientation by the mass and accretive homotopy; take m down to zero by continuity. Hence

    e^(−2β |a| N²) ≤ R_a(0) ≤ 1.

The upper bound is also immediate from unitary C_a and positive T_0^N. This yields π_+(0)≥[1+Σ_(a≠0)e^(−2β|a|N²)]/8, only about 1/8 in the weak-coupling growing regime. It does not make trivial electric flux dominate. At t>0, the same sheet has a signed integrand; dividing an inequality on the pointwise positive twist factor by the signed original partition does not preserve the inequality.

## Exact extension from the zero-mass transfer, no assumed pointwise Pf sign

The [original canonical signed-mass comparison, (4)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L48-L94) is an operator order using the full hole Fock factor. It therefore restricts to each reducing electric-flux sector just as it does to the Gauss-invariant space. Within each ω, ordered transfer eigenvalues then give

    q(t) Z_ω(0) ≤ Z_ω(t) ≤ Z_ω(0),  q(t)=(1−t)^(6N⁴).

It also holds for any sum of sectors. If δ=1−π_+ and δ₀=1−π_+(0), the exact useful resulting upper bound is

    δ(t) ≤ δ₀ / [δ₀ + q(t)(1−δ₀)],

with lower analogue qδ₀/[qδ₀+1−δ₀]. Equivalently the odds of nontrivial flux change by at most q^(−1). The same observation applies to the separate ± eigenspaces of any C_a and bounds the twist defect 1−R_a(t)=2 Pr_t[C_a=−1]. On a putative t≈g²≈1/log N band this q is exponentially small on scale N⁴/log N. The zero-mass sheet lower bound and this exact sector comparison therefore give no small static covariance there, even before asking about mixed mean oscillations.

Exact criterion: δ(t)= (1/8) Σ_(a≠0)[1−R_a(t)], so if every original twisted ratio is at least 1−ε then δ≤7ε/8. The [static mixed-covariance bound](c14_spatial_pressure_center_sector_obstruction.md) would then be ≤(63/2) ε N⁴/(1−t) under its worst-case observable oscillations. This states which side of the twisted free energy is needed: one must show the twisted partition **close to untwisted**, not just nonnegative or exponentially bounded below.

## Gap input, if it exists, and what is not obtained

At fixed cutoff, let λ_+ be the largest actual transfer eigenvalue in the trivial sector, and λ_ω the largest in another sector. For N≥1 positivity and trace class give

    Z_ω/Z_+ ≤ (λ_ω/λ_+)^(N−1) (Tr T_ω / λ_+).

This inequality is exact but requires both a relative transfer gap and a thermal multiplicity budget; fixed-cutoff Perron behavior alone, even if proved, would not certify a growing family. The actual t-comparison above degrades a putative relative leading gap by a factor (1−t)^(−6N³) on a single transfer step unless one controls the sector-dependent difference in hole densities. A scalar pure-gauge center argument does not supply that difference.

The next manageable readout is (a) R_a(t) or each leading electric-flux gap and relative thermal state count, uniformly along actual mass t and gauge scale, then (b) sector differences of the original action and hole means. No nontrivial spectral comparison or sign on the mixed covariance follows from the exact twist identity alone; the full C14 acceptance and dominant scale remain unresolved.
