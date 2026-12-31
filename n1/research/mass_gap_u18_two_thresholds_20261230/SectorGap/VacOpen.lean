import SectorGap.VacSpectrum

/-!
# Positive energy transports a zero from an open set

We only need to translate the entire word as a unit. Two future
directions suffice to reach the origin from any neighborhood.
-/

noncomputable section
namespace SectorGap.Exterior
open Filter Topology XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H) (f : H →L[ℂ] ℂ) (y : H)

theorem slide {x a : Momentum} (ha : ‖(splitPosition a).2‖ ≤ (splitPosition a).1)
    (hz : ∀ᶠ b in 𝓝 x, f (S.U (splitPosition b) y) = 0) (s : ℝ) :
    f (S.U (splitPosition (s • a + x)) y) = 0 := by
  have eq (t : ℝ) : S.U (splitPosition (t • a + x)) y =
      S.U (t • splitPosition a) (S.U (splitPosition x) y) := by
    rw [← ContinuousLinearMap.mul_apply,← S.U_add]
    rfl
  have ht : Tendsto (fun t : ℝ => t • a + x) (𝓝 0) (𝓝 x) := by
    simpa using ((continuous_id.smul (continuous_const (y := a))).add
      (continuous_const (y := x))).tendsto (0 : ℝ)
  rw [eq]
  exact ray S (splitPosition a) ha f (S.U (splitPosition x) y)
    ((ht.eventually hz).mono fun t h => by rw [← eq]; exact h) s

theorem from_open {x : Momentum}
    (hz : ∀ᶠ b in 𝓝 x, f (S.U (splitPosition b) y) = 0) : f y = 0 := by
  let k := |(splitPosition x).1| + ‖(splitPosition x).2‖
  let a : Momentum := EuclideanSpace.single 0 k
  have ea : splitPosition a = (k,0) := by
    apply Prod.ext
    · simp [splitPosition,a]
    · ext i
      simp [splitPosition,a]
  have ha : ‖(splitPosition a).2‖ ≤ (splitPosition a).1 := by
    rw [ea]
    simp only [norm_zero]
    unfold k
    positivity
  have hc : ‖(splitPosition (a+x)).2‖ ≤ (splitPosition (a+x)).1 := by
    change ‖(splitPosition a).2 + (splitPosition x).2‖ ≤
      (splitPosition a).1 + (splitPosition x).1
    rw [ea]
    simp only [zero_add]
    unfold k
    linarith [neg_le_abs (splitPosition x).1]
  have hsub : Tendsto (fun b : Momentum => b-a) (𝓝 (a+x)) (𝓝 x) := by
    simpa using (continuous_id.sub (continuous_const (y := a))).tendsto (a+x)
  have moved : ∀ᶠ b in 𝓝 (a+x), f (S.U (splitPosition b) y) = 0 := by
    filter_upwards [hsub.eventually (eventually_eventually_nhds.mpr hz)] with b h
    have bad := slide S f y ha (x := b-a) h 1
    rwa [one_smul,add_sub_cancel] at bad
  have done := slide S f y hc moved (-1)
  rw [neg_one_smul,neg_add_cancel,show splitPosition 0 = 0 from rfl,S.U_zero,
    ContinuousLinearMap.one_apply] at done
  exact done

#print axioms SectorGap.Exterior.slide
#print axioms SectorGap.Exterior.from_open
end SectorGap.Exterior
