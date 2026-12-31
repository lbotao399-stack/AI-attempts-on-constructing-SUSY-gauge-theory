import TargetProductReadings.Cutoff
import TargetProductReadings.Singleton

/-! Regulator periods and smooth cutoffs with a vanishing one-point sector and arbitrary compatible mixing. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

def familySize (B : ℕ+) (n : ℕ) : ℕ+ :=
  ⟨(n+1)^2,by positivity⟩ * 2 * B

theorem family_period (B : ℕ+) :
    Tendsto (fun n : ℕ => (familySize B n : ℝ) * (1 / ((n:ℝ)+1))) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  have hB : (1:ℝ) ≤ B := by exact_mod_cast B.property
  have e : (familySize B n : ℝ) = ((n:ℝ)+1)^2 * 2 * (B:ℝ) := by
    simp [familySize]
  rw [e,mul_one_div,le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  nlinarith [mul_le_mul_of_nonneg_left hB (sq_nonneg ((n:ℝ)+1))]

theorem centered_families :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ, ∀ (β : ℕ → ℝ)
      (Z : ℕ → Matrix Paper.Field Paper.Field ℂ), Tendsto β atTop atTop →
      (∀ n i j, ¬ (i.fermionic ↔ j.fermionic) → Z n i j = 0) →
      ∃ R : ℕ → Regulator, Admissible c R ∧ CenteredPath c R ∧
        ∀ n, (R n).size = familySize B n ∧ (R n).mesh = 1 / ((n:ℝ)+1) ∧
          (R n).beta = β n ∧ (R n).Z = Z n := by
  obtain ⟨B₀,h⟩ := centered_cutoffs
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨c,hc⟩ := h B hB
  refine ⟨c,fun β Z hβ hZ => ?_⟩
  let r : ℕ → Regulator := fun n => ⟨familySize B n,1 / ((n:ℝ)+1),β n,Z n,by positivity,hZ n⟩
  exact ⟨r,⟨hc.1,tendsto_one_div_add_atTop_nhds_zero_nat,hβ,family_period B⟩,
    hc.path (Eventually.of_forall fun n => ⟨⟨(n+1)^2,by positivity⟩,rfl⟩),
    fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

end
end TargetReconstruction.UniformOrder
