import TargetReconstruction.Rotation.PairStress
import TargetReconstruction.Rotation.PairTransform
import TargetReconstruction.Rotation.PairSum

/-! # Polynomial short-distance growth and the connected stress pair -/

namespace TargetReconstruction.Rotation
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

namespace Pair

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

private lemma scale {ε L C B : ℝ} (he : 0 < ε) (hL : 1 ≤ L) (heL : 1 ≤ ε*L)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (N K : ℕ) :
    (L^4 / Real.cos 1)^2 * (C / ε^N * (B * L^K))^2 ≤
      (C * B / Real.cos 1)^2 * L^((4+N+K)*2) := by
  have hl : 0 < L := by linarith
  have p := Real.cos_one_pos
  have e : C / ε^N ≤ C * L^N := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ he).mpr (by rwa [mul_comm])) _) hc
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right e (show 0 ≤ B * L^K by positivity)) 2) (sq_nonneg _)).trans
  rw [pow_mul,pow_add,pow_add]
  exact le_of_eq (by ring)

private lemma controls (ha : RightAngles o G) (v : V) :
    ∃ (M : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ m : Measure Space, IsFiniteMeasure m → m (ConeAt 3)ᶜ = 0 →
    (∀ x : Space, ε ≤ x 3 → kernel o G v v x = ∫ q, weight 3 (x 3 - ε) x q ∂m) →
    Local m ε (D / ε^M) M := by
  obtain ⟨N,C,s,hC,e⟩ := energy ha v
  obtain ⟨K,B,hB,d⟩ := bumps s
  let M := (4+N+K)*2
  let D := (C * B / Real.cos 1)^2
  refine ⟨M,D,sq_nonneg _,?_⟩
  intro ε he he' m hm hm' hf n hn
  let L := (n:ℝ)/ε
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ L := (one_le_div he).mpr (he'.trans hn')
  have heL : 1 ≤ ε*L := by unfold L; rwa [mul_div_cancel₀ _ he.ne']
  have lp : 0 < L := by linarith
  obtain ⟨b,hb,hs⟩ := d L hL
  have ht := small_time hb hL heL
  obtain ⟨hi,eq⟩ := transform hm' hf ht
  let A := (L^4 / Real.cos 1)^2
  refine ⟨fun q => A * square b ε q, hi.const_mul _, fun q =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_, ?_⟩
  · intro q hq hq'
    have u : q 3 ≤ L := (le_div_iff₀ he).mpr (by rwa [mul_comm])
    apply le_trans _ (mul_le_mul_of_nonneg_left (lower hb hL heL hq u) (sq_nonneg _))
    have cp := Real.cos_one_pos
    rw [← mul_pow]
    exact le_of_eq (by congr 1; field_simp)
  · rw [integral_const_mul, ← eq]
    have p := apply_nonneg (sem s) b
    apply (mul_le_mul_of_nonneg_left ((e ε he he' b hb.compact ht).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs
        (show 0 ≤ C / ε^N by positivity)) 2)) (sq_nonneg _)).trans
    apply (scale he hL heL hC hB N K).trans
    change D * ((n:ℝ)/ε)^M ≤ D / ε^M * n^M
    rw [div_pow]
    exact le_of_eq (by ring)

lemma growthBound (h : PointSpectral) : PairGrowth := by
  intro V _ _ o G ha hc v
  obtain ⟨M,D,hD,d⟩ := controls ha v
  refine ⟨M,Real.exp 1 * D * factor M * 4^M,?_⟩
  intro t ht ht'
  let ε := t/4
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := by unfold ε; linarith
  obtain ⟨m,hm,hm',hf⟩ := single h ha hc v he
  change ‖kernel o G v v (t • axis 3)‖ ≤ _
  rw [hf _ (by rw [ax]; unfold ε; linarith),ax,show t-ε = 3*ε by unfold ε; ring]
  apply (sumBound hm' he (by positivity) (d ε he he' m hm hm' hf) _).trans
  unfold ε
  rw [div_pow,div_div_eq_mul_div]
  exact le_of_eq (by ring)

end Pair

theorem pairGrowth_of (h : PointSpectral) : PairGrowth := Pair.growthBound h

theorem stressIsPair_of (h : PointSpectral) : StressIsPair :=
  Pair.stress h (pairGrowth_of h)

end
end TargetReconstruction.Rotation
