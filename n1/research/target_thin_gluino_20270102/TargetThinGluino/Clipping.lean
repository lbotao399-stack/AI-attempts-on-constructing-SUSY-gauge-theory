import TargetThinGluino.Physical
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! A continuous scalar cutoff eventually agrees with sign on each finite spectrum, even at zero. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open Filter Topology

attribute [local instance] YM.CF.opCStarAlgebra

def clip (m : ℕ) (t : ℝ) : ℝ := max (-1) (min 1 ((m:ℝ)*t))

theorem clip_continuous (m : ℕ) : Continuous (clip m) := by
  unfold clip
  fun_prop

theorem clip_eventually (x : ℝ) : ∀ᶠ m : ℕ in atTop, clip m x = Real.sign x := by
  rcases lt_trichotomy x 0 with h|h|h
  · obtain ⟨n,hn⟩ := exists_nat_gt (1/(-x))
    filter_upwards [eventually_ge_atTop n] with m hm
    have le : 1 / (-x) ≤ (m:ℝ) := hn.le.trans (by exact_mod_cast hm)
    have bound := (div_le_iff₀ (by linarith : 0 < -x)).mp le
    rw [Real.sign_of_neg h, clip, max_eq_left (min_le_of_right_le (by linarith))]
  · subst x; norm_num [clip]
  · obtain ⟨n,hn⟩ := exists_nat_gt (1/x)
    filter_upwards [eventually_ge_atTop n] with m hm
    have le : 1/x ≤ (m:ℝ) := hn.le.trans (by exact_mod_cast hm)
    rw [Real.sign_of_pos h, clip, min_eq_left ((div_le_iff₀ h).mp le), max_eq_right (by norm_num)]

theorem clipped (A : FieldOp N) :
    ∀ᶠ m : ℕ in atTop, cfc (clip m) A = cfc Real.sign A := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ x ∈ spectrum ℝ A, clip m x = Real.sign x :=
    (Matrix.finite_real_spectrum (A := A)).eventually_all.mpr (fun x _ => clip_eventually x)
  filter_upwards [h] with m hm
  exact cfc_congr (fun {x} hx => hm x hx)

end
end TargetThinGluino

#print axioms TargetThinGluino.clip
#print axioms TargetThinGluino.clip_continuous
#print axioms TargetThinGluino.clip_eventually
#print axioms TargetThinGluino.clipped
