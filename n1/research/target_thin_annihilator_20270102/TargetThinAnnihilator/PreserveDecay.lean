import TargetThinAnnihilator.Distances
import TargetThinAnnihilator.LetterPrice

/-! Transfer every nearest-neighbor power in the centered estimate to the bare word. A removed slot had unit distance on the original list. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
def distancePrice (K : ℕ) (Y p : ℝ) (P : List (Component N)) :=
  ∏ i ∈ P.toFinset, Y / (nearest K P i : ℝ)^p

theorem distancePrice_nn (K : ℕ) {Y : ℝ} (hY : 0 ≤ Y) (p : ℝ) (P : List (Component N)) :
    0 ≤ distancePrice K Y p P := by
  exact Finset.prod_nonneg fun _ _ => div_nonneg hY (Real.rpow_nonneg (by positivity) _)

theorem keep_distance {K : ℕ} (hK : 1 ≤ K) {Y p : ℝ} (hY : 1 ≤ Y) (hp : 0 ≤ p)
    {P v : List (Component N)} (hs : v.Sublist P) (hr : preserves P v) :
    distancePrice K Y p v ≤ distancePrice K Y p P := by
  have hn : 0 ≤ Y := zero_le_one.trans hY
  calc
    _ ≤ ∏ i ∈ v.toFinset, Y / (nearest K P i : ℝ)^p := by
      apply Finset.prod_le_prod (fun _ _ => div_nonneg hn (Real.rpow_nonneg (by positivity) _))
      intro i _
      have h₁ : (0:ℝ) < (nearest K P i : ℝ) := by exact_mod_cast nearest_pos hK P i
      exact div_le_div_of_nonneg_left hn (Real.rpow_pos_of_pos h₁ p)
        (Real.rpow_le_rpow h₁.le (by exact_mod_cast nearest_sub hs K i) hp)
    _ ≤ _ := by
      refine Finset.prod_le_prod_of_subset_of_one_le ?_
        (fun _ _ => div_nonneg hn (Real.rpow_nonneg (by positivity) _)) ?_
      · exact fun _ h => List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp h))
      · intro i hi hni
        rw [List.mem_toFinset] at hi hni
        rw [nearest_lost hr hK hi hni, Nat.cast_one, Real.one_rpow, div_one]
        exact hY

theorem raw_distance (hc : IsCutoff c) {K : ℕ} (hK : 1 ≤ K) {Y p A : ℝ}
    (hY : 1 ≤ Y) (hp : 0 ≤ p) (ha : 0 ≤ A) {P : List (Component N)}
    (hd : P.Nodup)
    (h : ∀ l : List (Component N), l.Sublist P → l.Nodup → preserves P l →
      l.length % 2 = P.length % 2 →
      centeredPrice β c l ≤ A * distancePrice K Y p l) :
    variation β c (fun _ => word P) ≤ 2 ^ countCuts P [] * (A * distancePrice K Y p P) := by
  have hn := mul_nonneg ha (distancePrice_nn K (zero_le_one.trans hY) p P)
  rw [← plain]
  refine mixed_bound hc hn P [] ?_
  intro l hl hr he
  rw [phased]
  rw [List.append_nil] at hl hr
  rw [List.length_nil, add_zero] at he
  exact (h l hl (hd.sublist hl) hr he).trans (mul_le_mul_of_nonneg_left (keep_distance hK hY hp hl hr) ha)

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.distancePrice
#print axioms TargetThinAnnihilator.distancePrice_nn
#print axioms TargetThinAnnihilator.keep_distance
#print axioms TargetThinAnnihilator.raw_distance
