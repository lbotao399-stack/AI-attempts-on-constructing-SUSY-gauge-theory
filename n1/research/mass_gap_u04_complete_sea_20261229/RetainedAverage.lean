import XuGap.RetainedIntegral
import XuGap.RetainedSplit

/-!
# Integrate after splitting the compulsory list

Random rows keep their occurrence labels under assignment. A
nonnegative density is used once, even in the two factors under
a square root.
-/

noncomputable section
open MeasureTheory XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {J K : Type} (j : List J)

theorem assign_map (x : J → K) (F : List K → List K → ℝ) :
    assign (j.map x) F = assign j (fun a b => F (a.map x) (b.map x)) := by
  induction j generalizing F with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,assign_cons,assign_cons,ih,ih]
    rfl

theorem split_scale (y : ℝ) (hy : 0 ≤ y) (F : List J → ℝ) :
    splitSum j (fun a => y * F a) = y * splitSum j F := by
  unfold splitSum
  rw [← sum_smul]
  congr 1
  funext a b
  rw [show y * F a * (y * F b) = y^2 * (F a * F b) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hy]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem assign_integral (F : List J → List J → Ω → ℝ) (h : ∀ a b, Integrable (F a b) μ) :
    Integrable (fun w => assign j (fun a b => F a b w)) μ ∧
      (∫ w, assign j (fun a b => F a b w) ∂μ) =
        assign j (fun a b => ∫ w, F a b w ∂μ) := by
  induction j generalizing F with
  | nil => exact ⟨h [] [],rfl⟩
  | cons x xs ih =>
    obtain ⟨hp,ep⟩ := ih (fun a b => F (x::a) b) (fun a b => h _ _)
    obtain ⟨hq,eq⟩ := ih (fun a b => F a (x::b)) (fun a b => h _ _)
    simp only [assign_cons]
    exact ⟨hp.add hq,(integral_add hp hq).trans (congrArg₂ (· + ·) ep eq)⟩

theorem split_average (F : Ω → List J → ℝ) (h : ∀ a, Integrable (fun w => F w a) μ)
    (s : ∀ w a, 0 ≤ F w a) :
    Integrable (fun w => splitSum j (F w)) μ ∧
      (∫ w, splitSum j (F w) ∂μ) ≤ splitSum j (fun a => ∫ w, F w a ∂μ) := by
  obtain ⟨p,q⟩ := assign_integral j (fun a b w => √(F w a * F w b))
    (fun a b => root_integrable (h a) (h b) (fun w => s w a) (fun w => s w b))
  exact ⟨p,q.le.trans (sum_mono _ _ _ fun a b =>
    two_readings (h a) (h b) (fun w => s w a) (fun w => s w b))⟩

#print axioms XuGap.OriginalMeasure.Occupied.Mass.assign_map
#print axioms XuGap.OriginalMeasure.Occupied.Mass.split_scale
#print axioms XuGap.OriginalMeasure.Occupied.Mass.assign_integral
#print axioms XuGap.OriginalMeasure.Occupied.Mass.split_average

end XuGap.OriginalMeasure.Occupied.Mass
