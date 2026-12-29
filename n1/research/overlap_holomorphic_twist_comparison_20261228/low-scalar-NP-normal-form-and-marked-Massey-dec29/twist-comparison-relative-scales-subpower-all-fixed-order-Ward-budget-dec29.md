# Exact subpower perturbative scales and all-fixed-order separated Ward error budget (Dec29)

This strengthens the earlier coarse k≤23 Ward-error budget using the independently accepted arbitrary-small-loss fixed-schedule norm estimates in the exact NP log-rate theorem. It does not prove any coefficient expansion or raw physical Q_n comparison.

Use the original First.md blob7e2782608c928f42c08c2967ecef9a8501b63f94 §2 exact fixed source and receiver: physical B_* in the unique scalar top-w4 line spanned by i_l B, qB_*=C≠0, C sector absent through lower w=7/2. First explicitly derives
 I_l^{-1} B_*=λ_l i_l B,
 I_l^{-1} C=phase^{-1} M^{1/2} λ_l i_l T_l B,
 T_l B=γ_l C^0
with uniformly bounded i_l and its left inverse (C^0 fixed nonzero normalized receiver). At fixed ε original proof gives γ≥const M^-4ε. The accepted exact log-rate proof strengthened the original Columns/Symmetry estimates to arbitrary fixed δ>0 on the **same** increasing schedule, with fixed engineering top quotient and uniformly bounded complement projection. Apply those two-sided norm estimates to these same fixed B_*,C. We obtain
  |λ_l|≤C_δ M^δ,
  ||I_l^{-1} C||≥c_δ M^{1/2−δ}
(for the latter project to the genuine w=9/2 top quotient where C nonzero; no lower sector contribution). Bounded i_l yields |γ_l|≥c'_δ M^{-2δ}. Since T_l→0, γ_l→0 and in particular is bounded. Hence
  |γ_l|=M^{o(1)}.
This robust argument uses First's explicit fixed physical source/receiver line, not a general lower bound on a potentially moving tree complement.

Original Product/Scale #1103 gives γ_l/α_l→2 and α_l/ζ_l→0, with ζ_l→0 from First(3). Thus |α_l|=M^{o(1)}, and |ζ_l|≥|α_l| eventually while bounded above, so |ζ_l|=M^{o(1)} as well. In particular t_l=α_l/ζ_l→0 with |t_l|=M^{o(1)}, and for every fixed k≥1
  |α_l|^k/|ζ_l|^{k−1}=M^{o(1)}.
The original actual separated Ward chain-rule remainder O(M^{-1+5ε}), ε=1/100, is therefore o(|α_l|^k/|ζ_l|^{k−1}) for **all fixed k**, not just k≤23 from the coarse original ε bound. Constants may depend on fixed finite cutoff, operation word, and chosen k; no uniform bound for k→∞ and no retuning of schedule. This confirms that the explicit negative-power finite separated error itself is not the bottleneck of any fixed relative perturbative coefficient comparison, although the actual same-history matrix expansions and mixing remain unproved.

For the previous conditional ξ≠0 physical NP arrow, |κ_T,l|=M^{-6+o(1)} in the norm-one diagonal quotient units. Thus for any fixed k, its ratio to a relative perturbative scale α^k/ζ^{k−1} also has size M^{-6+o(1)}, and likewise κ_T/t_l^k (or κ_D/t_l^k) is beyond every fixed t power, with the same exact lim g² log absolute=−8π² on the same canonical running. This sharper resolution of scales does not fix a prefactor, identify t with a particular analytic bare-g expansion, or prove that raw higher physical Q_n coefficients exist. All actual finite chain/analytic inputs remain those of First/Product/Scale and original Columns/Symmetry; no score.
