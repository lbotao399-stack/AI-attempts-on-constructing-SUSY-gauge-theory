# Exact exterior projector condition for a linear AP trace tail

Let A enclose the marked/interaction cut region. Suppose every interleaved slab and AP seam preserves exterior Peter–Weyl label sectors. Then for each exterior label ℓ, its kinetic factor is scalar λ_ℓ and the full signed readout is a direct sum

    R=Σ_ℓ λ_ℓ^N Tr_ℓ[J_ℓ ∏_j (M_(j,ℓ) K_in,ℓ)].

If each interior block trace is in absolute value ≤C Tr_ℓ K_in,ℓ^N, then removing entire exterior sectors has absolute error ≤CZ_K Pr_K(exterior bad), with Z_K=Tr K^N. Uniformly bounded multipliers give one such C by Schatten Hölder restricted to the interior; no N-th root of the exterior probability enters. Support and preservation must be shown for all slabs, not merely the marked operator. One may apply per term when finite sums of local marks require different A, accumulating their individual norm budgets.

The obstruction is exact already on one edge. Let K=diag(1,τ), truncate to its first sector and put the sector-swap S at two adjacent marked slabs. Then Tr(S K S K^(N−1))=τ+τ^(N−1), the truncated reading is zero, but the discarded full kinetic probability is τ^N/(1+τ^N). Thus locality of marks alone cannot give a uniform linear trace-mass tail. Native spatial Wilson multipliers and general gluino hops at each slice need a certified splitting into preserved sectors and off-diagonal terms. This does not give the physical AP Ward margin.

For unmarked actual positive transfer B there is a separate loss bound 0≤Tr B^N−Tr(PBP)^N≤N Tr[(1−P)B^N]. Set B'=B^1/2 P B^1/2≤B; then B' and PBP have the same nonzero spectrum and convexity of Tr X^N gives the upper estimate from its tangent at B. This requires the actual interacting occupation probability, not the auxiliary kinetic one.
