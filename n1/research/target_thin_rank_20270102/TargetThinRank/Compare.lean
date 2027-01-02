import TargetThinRank.Constant

/-! Only the finitely many detector rows have to converge at this stage. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable {Ω : Type} {l : Filter Ω} {A : Ω → I → E →L[ℂ] ℂ}

theorem compare (f : ∀ i, Tendsto (fun a => A a i) l (𝓝 (F i)))
    (s : Finset I) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ a in l, ∀ x : E, (∀ i ∈ s, ‖A a i x‖ ≤ δ * ‖x‖) →
      ∀ i ∈ s, ‖F i x‖ ≤ 2 * δ * ‖x‖ := by
  have z : ∀ᶠ a in l, ∀ i ∈ s, dist (A a i) (F i) < δ :=
    (eventually_all_finset s).mpr fun i _ => Metric.tendsto_nhds.mp (f i) δ p
  filter_upwards [z] with a h x k i hi
  have b : ‖(F i - A a i) x‖ ≤ δ * ‖x‖ := by
    apply ((F i - A a i).le_opNorm x).trans
    exact mul_le_mul_of_nonneg_right
      (by rw [← dist_eq_norm,dist_comm]; exact (h i hi).le) (norm_nonneg x)
  rw [_root_.sub_apply] at b
  linarith [norm_sub_norm_le (F i x) (A a i x),k i hi]

end
end TargetThinRank

#print axioms TargetThinRank.compare
