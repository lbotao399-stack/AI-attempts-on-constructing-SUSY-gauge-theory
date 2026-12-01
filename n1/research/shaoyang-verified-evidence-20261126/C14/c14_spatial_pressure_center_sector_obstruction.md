# Original thermal C14: distinct static center-sector contribution to spatial-action / hole response

Use the original compact Wilson–Majorana thermal transfer, same signed thermal denominator and original mass m=−t. The [exact mixed contact calculation](c14_original_spatial_current_contact.md) uses the actual spatial Wilson multiplier O=S_sp/N³ (dimensionless average), not the full Wilson beta derivative. Here $S_{sp}=\sum_{p\;\mathrm{spatial}}(1-\Re\operatorname{tr}_2U_p/2)$, not the four-times convention $S_W$. The sectors are electric-flux center characters on the Gauss space, not link-angle bins or fermion parity. Its relative operator O_r commutes with the one-slice hole A, but neither is known to commute with T. Here the original Wilson geometry gives an additional exact split of genuine static disorder before any temporal screening estimate.

## Exact physical sector split

For each of the three spatial directions, multiply by −I all positively directed links crossing one fixed transverse cut in that direction in the spatial torus. These three operators are commuting involutions on the transfer Hilbert space. Each plaquette crosses a cut zero or twice, so S_sp is invariant. The adjoint matrices of every link are unchanged, so the original coherent pairing, hole multipliers and the physical gauge projection commute with all three involutions. The positive temporal Wilson convolution commutes because its one-link kernel depends on U_b V_b^(-1) and simultaneous multiplication of U_b,V_b by −I cancels. Thus T, the unitary polar lift, O_r, and A commute with the involutions; this is a statement on the original Gauss-invariant Hilbert space, not a replacement of signed weights by absolute weights. The same conclusion holds throughout the real allowed t cap and the spatial h deformation. The characters ω belong to {±1}³; empty sectors are dropped.

Let Z_ω=Tr(T_ω^N), π_ω=Z_ω/Z (nonnegative since T is positive), and write Obar_ω,Abar_ω for the original sector normalized one-point means. With the **integer-time** thermal mixed sum, exact block diagonal trace and centering give

    −∂_t C_t
      = Σ_ω π_ω M_ω + N Cov_π(Obar_ω,Abar_ω),                  (1)
    M_ω = Σ_(r=0,...,N−1) Tr(O_(r,ω),c ρ_ω^(r/N) A_ω,c ρ_ω^(1−r/N)),
    ρ_ω = (T_ω^N)/Z_ω.

Each within-sector factor has been centered on its own sector; cross terms with one scalar factor vanish by that centering. This is one explicit **fully static** component of the physical spectral diagonal and has no spacetime screening factor. Equivalently π′_ω=−N π_ω(Abar_ω−Abar), by differentiating the original normalized sector weights. The result is invariant under the location of the cut (changing the cut by a coboundary acts as local central gauge transformation on invariant states).

The exact second term can also be written as (N/2)Σ_(ω,ω′) π_ω π_ω′ (Obar_ω−Obar_ω′)(Abar_ω−Abar_ω′). Neither spatial Wilson positivity nor one-form center symmetry puts a common ordering on these sector means. The symmetry provides superselection, not equivalence between its different characters. This cannot give the sign of the full mixed sum, even if every within-sector connected correlation were screened. Conversely this is not a lower bound: if one sector dominates, or the sector means become equal, the static term can be small.

## Precise useful bounds and missing scaling

For any selected reference sector ω₀ with weight 1−δ,

    |Cov_π(Obar_ω,Abar_ω)| ≤ δ osc_ω(Obar_ω) osc_ω(Abar_ω).

Proof: the pair-difference form and probability of at least one nonreference draw ≤2δ. The physical hole bound gives osc Abar ≤6N³/(1−t), and osc Obar≤6 for a three-orientation spatial plaquette sum per spatial site. Thus this brute-force guaranteed static price is ≤36 δ N⁴/(1−t), not volume independent. On a mass interval of width Θ(1/log N), δ=O(log N/N⁴) would suffice for a bounded integrated contribution by this worst-case estimate, or one can instead certify the much weaker *actual product* of oscillations and weights. A transfer gap for the leading eigenvalue in each sector alone does not control π_ω ratios without bounds on relative sector free energies and thermal multiplicities. Within-sector diagonal fluctuations still remain after this split.

The exact next readout is therefore two different quantities in the **same** original thermal law: (i) weights Z_ω/Z and sector means of spatial action and holes, and (ii) within-sector mixed integer-time integrated connected correlations. A pure gauge plaquette estimate cannot determine (i), and positivity of Wilson/Fock transfer only bounds the separate norms, not the signs or magnitudes of these mixed products. No evidence obtained here identifies which term dominates on the actual possible t≈g²≈1/log N trajectory. For comparison, at t fixed and any N both the relative spectral sum and the term in (1) are well defined; this does not give the needed uniform limit or close C14.
