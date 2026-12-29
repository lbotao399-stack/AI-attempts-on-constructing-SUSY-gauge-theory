import XuGap.CompleteEquation
import XuGap.CompleteDegree
import XuGap.MassInvertible

/-!
# Compare the two actual kets at every centered degree

The empty coefficients have not yet been identified. Cross
multiplication makes this comparison independent of that step.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] {U : Config n} {m β : ℝ}
    (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
include ha hm

theorem choose_row (u : Test (Slot n)) : ∃ f, u = f ᵥ* massive U m := by
  have hg := (Matrix.isUnit_iff_isUnit_det _).mp (massive_unit β U m ha hm)
  exact ⟨u ᵥ* (massive U m)⁻¹,by
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hg,Matrix.vecMul_one]⟩

theorem compare_word {s : ℂ} (hs : s^2 = 1-(m:ℂ))
    {k : ℕ} {a : Bra (Slot n)} (h : Degree charge k a) :
    inserted U m 1 * fieldKet U m a = s^k * vacuum U m * inserted U m a := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    apply h.compare (fieldKet U m) (inserted U m) (inserted U m 1) (s^k * vacuum U m)
    · intro hk
      rw [hk,pow_zero,one_mul,field_empty,mul_comm]
    intro j hk u b hb
    obtain ⟨f,rfl⟩ := choose_row ha hm u
    rw [physical_equation m f b ha,inserted_equation m f b ha]
    cases j with
    | zero =>
      rw [hb.bottom rfl,map_zero,map_zero,mul_zero,neg_zero,mul_zero,mul_zero]
    | succ i =>
      have he := ih i (by omega) (hb.lower (direction U f))
      calc
        _ = -(1-(m:ℂ)) * (inserted U m 1 * fieldKet U m (remove (direction U f) b)) := by ring
        _ = _ := by rw [he,hk,pow_succ,pow_succ,← hs]; ring

#print axioms XuGap.OriginalMeasure.Occupied.Mass.choose_row
#print axioms XuGap.OriginalMeasure.Occupied.Mass.compare_word

end XuGap.OriginalMeasure.Occupied.Mass
