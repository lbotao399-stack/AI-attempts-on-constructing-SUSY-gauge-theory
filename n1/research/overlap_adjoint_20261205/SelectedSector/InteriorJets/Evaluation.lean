import InteriorJets.Difference

/-! Measurability of each contracted derivative follows from measurability at fixed arguments. The integrated variable may carry arbitrary measurable hard tests. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Filter Topology
variable {E Ω : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {K : ℕ} (f : Ω → E → ℂ)
    (df : ∀ z, ContDiff ℝ K (f z)) (mf : ∀ y, Measurable (fun z => f z y))

include df mf in
theorem measured (n : ℕ) (hk : n ≤ K) (x : E) (v : Fin n → E) :
    Measurable (fun z => iteratedFDeriv ℝ n (f z) x v) := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_apply]
    exact mf x
  | succ n ih =>
    have hn := Nat.le_of_succ_le hk
    let g := fun (m : ℕ) z => ((m:ℝ)+1) •
      (iteratedFDeriv ℝ n (f z) (x+((m:ℝ)+1)⁻¹ • v 0) (Fin.tail v) -
       iteratedFDeriv ℝ n (f z) x (Fin.tail v))
    refine measurable_of_tendsto_metrizable (f := g) (fun m => ?_) ?_
    · exact ((ih hn (x+((m:ℝ)+1)⁻¹ • v 0) (Fin.tail v)).sub (ih hn x (Fin.tail v))).const_smul ((m:ℝ)+1)
    · exact tendsto_pi_nhds.mpr fun z => limit x v (f z) (df z) hk

omit [MeasurableSpace Ω] in
theorem on_unit {n : ℕ} (v : Fin n → E) (hv : ∀ i, ‖v i‖ ≤ 1) (g : E → ℂ) (x : E) :
    ‖iteratedFDeriv ℝ n g x v‖ ≤ ‖iteratedFDeriv ℝ n g x‖ :=
  ((iteratedFDeriv ℝ n g x).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hv i)))

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.measured
#print axioms XuGap.InteriorJets.on_unit
