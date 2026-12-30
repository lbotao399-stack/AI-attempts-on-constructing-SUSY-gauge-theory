import PairedWords.Charge

/-! Sum the full operator exponential in a complete normed algebra. The bound does not divide by the size of any factor. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A I : Type} [NormedRing A] {a b c d ε : ℝ} {x y u v : A}

theorem charge_total {f g : I → A} {s t : I → ℝ}
    (h : ∀ i, Charge ε (s i) (t i) (f i) (g i)) (U : Finset I) :
    Charge ε (∑ i ∈ U, s i) (∑ i ∈ U, t i) (∑ i ∈ U, f i) (∑ i ∈ U, g i) := by
  refine ⟨Finset.sum_le_sum fun i _ => (h i).1,?_⟩
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  exact Within.sum U fun i _ => (h i).2

theorem charge_series {f g : I → A} {s t : I → ℝ}
    (h : ∀ i, Charge ε (s i) (t i) (f i) (g i))
    (hf : HasSum f x) (hg : HasSum g y) (hs : HasSum s a) (ht : HasSum t b) :
    Charge ε a b x y := by
  have m := charge_total h
  unfold HasSum at hf hg hs ht
  exact ⟨le_of_tendsto_of_tendsto' hs ht (fun U => (m U).1),
    le_of_tendsto_of_tendsto' hf.norm hs (fun U => (m U).2.left),
    le_of_tendsto_of_tendsto' hg.norm hs (fun U => (m U).2.right),
    le_of_tendsto_of_tendsto' (hf.sub hg).norm ((ht.sub hs).mul_const ε)
      (fun U => (m U).2.bound)⟩

variable [NormedAlgebra ℝ A]

theorem Charge.scale (h : Charge ε a b x y) (hc : 0 ≤ c) :
    Charge ε (c*a) (c*b) (c • x) (c • y) := by
  refine ⟨mul_le_mul_of_nonneg_left h.1 hc,?_⟩
  constructor
  · rw [norm_smul,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left h.2.left hc
  · rw [norm_smul,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left h.2.right hc
  · rw [← smul_sub,norm_smul,Real.norm_of_nonneg hc,← mul_sub,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.2.bound hc

theorem Charge.exp [CompleteSpace A] (h : Charge ε a b x y) (he : 0 ≤ ε)
    (h₁ : ‖(1 : A)‖ ≤ 1) :
    Charge ε (Real.exp a) (Real.exp b) (NormedSpace.exp ℝ x) (NormedSpace.exp ℝ y) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum,NormedSpace.exp_eq_tsum]
  apply charge_series _ (NormedSpace.expSeries_summable' (𝕂 := ℝ) x).hasSum
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) y).hasSum (NormedSpace.expSeries_summable' (𝕂 := ℝ) a).hasSum
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) b).hasSum
  exact fun i => (h.pow he h₁ i).scale (c := ((i.factorial : ℝ)⁻¹)) (by positivity)

#print axioms PairedWords.charge_total
#print axioms PairedWords.charge_series
#print axioms PairedWords.Charge.scale
#print axioms PairedWords.Charge.exp

end PairedWords
end
