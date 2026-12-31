import TargetUniformOrder.Net
import TargetUniformOrder.Forms

/-! Make the cutoff threshold uniform at fixed period by a finite internal net. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {A : ArrayForm X} {K : Set X} {s : Orders} {m : ℕ}

variable [FiniteDimensional ℝ X]

theorem simultaneous (hK : IsCompact K) (hm : FixedPeriod A K s m)
    (T : Set (TestSpace X)) (hs : T ⊆ testsOn K)
    (hT : ∀ f ∈ T, gauge (extra s) f ≤ 1) {D : ℝ}
    (hD : ∀ f ∈ T, ∀ᶠ n in atTop, ‖A m n f‖ ≤ D) :
    ∀ᶠ n in atTop, ∀ f ∈ T, ‖A m n f‖ ≤ 1 + D := by
  obtain ⟨B,hB,h⟩ := hm
  have hB' : 0 < B + 1 := by positivity
  have hε := one_div_pos.mpr hB'
  obtain ⟨t,ht,htT,ha⟩ := finite_net hK T hs hT _ hε
  letI := ht.fintype
  have hall : ∀ᶠ n in atTop, ∀ g : t, ‖A m n g.val‖ ≤ D :=
    eventually_all.mpr (fun g => hD g.val (htT g.property))
  filter_upwards [h,hall] with n hn hann
  intro f hf
  obtain ⟨g,hg,hd⟩ := ha f hf
  have hb := hn (f - g) (tsupport_sub_subset hK.isClosed (hs hf) (hs (htT hg)))
  rw [map_sub] at hb
  have hu : B * gauge s (f - g) ≤ 1 := calc
    _ ≤ (B + 1) * (1 / (B+1)) := mul_le_mul (le_add_of_nonneg_right zero_le_one)
      hd (apply_nonneg _ _) hB'.le
    _ = 1 := mul_div_cancel₀ _ hB'.ne'
  exact le_trans (norm_le_norm_sub_add (A m n f) (A m n g))
    (add_le_add (hb.trans hu) (hann ⟨g,hg⟩))

end
end TargetReconstruction.UniformOrder
