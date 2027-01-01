# Actual countable held-path integration and chronological coefficient sum native leaf

Dec31. Complements accepted exact Curved path series and finite truncation note. Native Mathlib exact current API verified at Mathlib/MeasureTheory/Integral/DominatedConvergence.lean lines 88–114: hasSum_integral_of_summable_integral_norm, integral_tsum_of_summable_integral_norm. Two distinct levels are essential: within one actual fixed held chart/marginal use same measure to interchange path series and integral; across distinct selected charts and components with different used Gaussian coordinates, sum their ALREADY integrated numerical coefficients. No fictitious common independent product law or different denominator.

Fix actual component and fixed held chart shape Z from B1 ActualChronologicalHeldPathSource432; its selected measure μ is the literal actual Gaussian used-principal marginal and same Haar/tag held law (complex ratio absorbed as complex payload, μ positive real comparison). Actual countable path term index ι is the complete physical decorated Neumann/route/graph subset series on that shape with all occurrence and divisor signs. For each finite output subset o, set F(i,o,z) to literal term's actualOutputCoefficient o (actual selected vector term z), including actual mandatory/frozen ratio/score exponential coefficients, not arbitrary guessed vector. hCost integrated all-output term supplies nonnegative c_i with
  Σ_o ∫ ||F(i,o,z)|| dμ ≤ c_i,  Σ_i c_i < ∞
at fixed physical chart and support reserve. Every term integrable by actual protected Gaussian/Haar/tag bound. This is a coefficientwise true-sum version of original (12.5),(12.9); the same full all-output sum is essential, no #targets factor.

Then for fixed o, Σ_i ∫||F(i,o)||≤Σ_i c_i, so summable. Exact Mathlib:
 MeasureTheory.hasSum_integral_of_summable_integral_norm (fun i => hIntegrable i o) hSummable
 has sum of actual numerical component coefficients equal to ∫ z, Σ_i F(i,o,z) ∂μ.
No need unproved pointwise absolute convergence theorem to invoke this API (it follows from its proof). Independently actual uniform signed path series equals true coefficient on full-live chart, payload zero otherwise, so RHS is exact physical selected coefficient. Use finite sums if finite Truncation, no need assume exact finite inverse.

For each finite s⊂ι,
  Σ_o ||Σ_{i∈s} ∫ F(i,o)|| ≤ Σ_{i∈s} Σ_o ∫||F(i,o)|| ≤ Σ_{i∈s} c_i ≤ Σ_i c_i.
This follows triangle, norm_integral_le_integral_norm, finite sum commute, actual all-output term cap. Since each o HasSum to exact selected coefficient, finite sum of norms converges along atTop on finite subsets; le_of_tendsto with constant upper bound gives whole exact all-output cap. This avoids any fragile exchange of finite output sum and infinite sum or factor 2^{#slots}. If truncated path banks indexed by increasing M not every arbitrary s, choose increasing finite sets exhausting ι and use same limit.

Proof recipe native source (not replayed, use actual F coefficients from chosen component):
  have hIntNonneg (i o) : 0 ≤ ∫ z, ‖F i o z‖ ∂μ := integral_nonneg (fun z => norm_nonneg _)
  have hsub i o : (∫ z, ‖F i o z‖ ∂μ) ≤ c i :=
    (Finset.single_le_sum (fun j _ => hIntNonneg i j) (Finset.mem_univ o)).trans (hcap i)
  have hsum o : Summable (fun i => ∫ z, ‖F i o z‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun i => hIntNonneg i o) (fun i => hsub i o) hc
  have hLimit o := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (fun i => hIntegrable i o) (hsum o)
  -- hLimit o is HasSum, i.e. Tendsto finite partial sums to exact integral.
  -- finite sum norm map is continuous, use tendsto_finsetSum and norm of HasSum.
  -- bound each finite sum by triangle, norm_integral_le_integral_norm, sum_comm, hcap,
  -- Finset sum ≤ tsum via summable nonnegative c; le_of_tendsto.
Actual exact Mathlib file requires Countable ι and Integrable each; appropriate scalar ℂ complete space. These names verified literal source, tactic proof itself not compiled. If theorem names differ at exact 4.32 pin, use existing HasSum/finite-sum methods, not new assumptions.

Across selected graph/log/restore histories different charts may have different actual used coordinates, so do NOT feed them into same μ above. For each already integrated numerical output c_{r,o} on its true held measure, original rooted plane-tree majorant gives Σ_o|c_{r,o}| weighted by complete support ≤b_r, summable over countable selected physical records r. Use same finite partial-sum inequality on numerical complexes (no integral) to obtain full actual rooted output norm. The absolute convergent chronological gas/log/restore identity identifies these actual coefficients, as original Components §5; signs/first factorial each preserved by independent selected row bank. Fixed stage then all original finite stages. No integration interchange across UV or period. This is smallest countable native leaf: use prior finite B1 actual integrated bound to supply per-record c_i/b_r, not just a cardinality-dependent scalar sum. Native dynamic construction of complete actual record family and proof of its measurable path equality still remain to register, but the limit transport does not require an extra dynamical estimate.