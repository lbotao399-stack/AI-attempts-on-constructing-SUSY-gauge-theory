import XuGap.EffectSeparation
import XuGap.ConeStrict
import XuGap.TensorGap

/-!
# Xu D.3. A common polynomial for the full output in units H/E
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

abbrev LiftEnergy := Set.Ioc (0:ℝ) (1/8)

def approachZero : Filter LiftEnergy :=
  comap (fun E : LiftEnergy => (E:ℝ)) (𝓝[>] 0)

theorem from_lift {Y : Type*} {l : Filter Y} {f : ℝ → Y}
    (h : Tendsto (fun E : LiftEnergy => f E) approachZero l) :
    Tendsto f (𝓝[>] 0) l := by
  have a : Set.range (fun E : LiftEnergy => (E:ℝ)) ∈ 𝓝[>] 0 :=
    low_energy.mono fun E h => ⟨⟨E,h⟩,rfl⟩
  exact (tendsto_comap'_iff a).mp h

theorem scale_tendsto {K : ℝ} (hk : 0 < K) :
    Tendsto (fun E : LiftEnergy => K * (E:ℝ)) approachZero (𝓝[>] 0) := by
  have a : Tendsto (fun E : LiftEnergy => (E:ℝ)) approachZero (𝓝[>] 0) := tendsto_comap
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun E => mul_pos hk E.2.1⟩
  simpa using (a.mono_right nhdsWithin_le_nhds).const_mul K

theorem fifth_growth {d C B : ℝ} {m : ℕ} (hc : 0 ≤ C) (hb : 0 ≤ B)
    (E : LiftEnergy) {K : ℝ} (hk : 1 ≤ K)
    (low : K * E.val ≤ 1/8 → d ≤ C * (K * E.val)^5)
    (high : d ≤ B * (1 + K * E.val)^m) :
    d / E.val^5 ≤ (C + 8^5 * B * 2^m) * K^(5+m) := by
  have he := E.property.1
  have hu : E.val ≤ 1 := by linarith [E.property.2]
  have hp : 0 < K := by linarith
  rw [div_le_iff₀ (by positivity : 0 < E.val^5),pow_add]
  rcases le_total (K * E.val) (1/8) with h | h
  · refine (low h).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (le_add_of_nonneg_right (by positivity))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk)) (by positivity)
      (by positivity)) (by positivity)
  have a : 1 + K * E.val ≤ 2 * K := by nlinarith
  have b : 1 ≤ (8 * (K * E.val))^5 := one_le_pow₀ (by linarith)
  calc
    d ≤ B * (1 + K * E.val)^m := high
    _ ≤ B * (2 * K)^m := by gcongr
    _ ≤ (8 * (K * E.val))^5 * (B * (2 * K)^m) :=
      le_mul_of_one_le_left (by positivity) b
    _ = 8^5 * B * 2^m * (K^5 * K^m) * E.val^5 := by rw [mul_pow 2 K m]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hc

#print axioms XuGap.from_lift
#print axioms XuGap.scale_tendsto
#print axioms XuGap.fifth_growth

end XuGap
