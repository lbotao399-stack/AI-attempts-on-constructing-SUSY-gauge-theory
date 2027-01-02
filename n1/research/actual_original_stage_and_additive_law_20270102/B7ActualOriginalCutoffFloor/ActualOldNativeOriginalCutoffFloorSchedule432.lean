import Mathlib.Data.Real.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Original §10.2 cutoff R=floor(rOwner/10^5) in fine units, and
the actual weak coarse radius from the same signed physical row theorem.
L and K (the raw route length, not the Box ratio) are fixed before v. -/
namespace Step17Source.Occupied.Marked
open Filter
noncomputable section
set_option maxHeartbeats 500000

def actualOldNativeOriginalFineCut432 (r : ℝ) : ℕ := ⌊r / 100000⌋₊

def actualOldNativeOriginalTailCut432 (L : ℕ) (r : ℝ) : ℕ :=
  actualOldNativeOriginalFineCut432 r / L

def actualOldNativeOriginalWeakBall432 (L K : ℕ) (r : ℝ) : ℕ :=
  3 * actualOldNativeOriginalTailCut432 L r + 4 * (K / L) + 10

theorem actualOldNativeOriginalCutoffFloor432 (L : ℕ) (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r) :
    let R := actualOldNativeOriginalFineCut432 r
    let rt := actualOldNativeOriginalTailCut432 L r
    L * rt ≤ R ∧ rt ≤ R / L ∧
      (rt : ℝ) ≤ r / 100000 ∧
      r ≤ (100000 : ℝ) * (L : ℝ) * ((rt : ℝ) + 2) := by
  intro R rt
  have hR : R = ⌊r / 100000⌋₊ := rfl
  have ht : rt = R / L := rfl
  have hd : L * rt ≤ R := by rw [ht, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hmod := Nat.mod_lt R hL
  have hdiv := Nat.mod_add_div R L
  have hrem : R < L * rt + L := by rw [ht]; omega
  have hRc : (R : ℝ) ≤ r / 100000 := by rw [hR]; exact Nat.floor_le (by positivity)
  have hRf : r / 100000 < (R : ℝ) + 1 := by rw [hR]; exact Nat.lt_floor_add_one _
  have hLc : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have htR : rt ≤ R := by rw [ht]; exact Nat.div_le_self R L
  have htRc : (rt : ℝ) ≤ (R : ℝ) := by exact_mod_cast htR
  have hremc : (R : ℝ) < (L : ℝ) * (rt : ℝ) + (L : ℝ) := by exact_mod_cast hrem
  refine ⟨hd, ht.le, htRc.trans hRc, ?_⟩
  nlinarith only [hRf, hremc, hLc]

theorem actualOldNativeOriginalCutoffSchedule432
    (L K : ℕ) (hL : 0 < L) (r : ℝ → ℝ) (cr Cr : ℝ)
    (hc : 0 < cr) (hC : 0 ≤ Cr)
    (hr : ∀ᶠ v in atTop, cr * v^2 ≤ r v ∧ r v ≤ Cr * v^2) :
    let R := fun v => actualOldNativeOriginalFineCut432 (r v)
    let rt := fun v => actualOldNativeOriginalTailCut432 L (r v)
    let D := fun v => actualOldNativeOriginalWeakBall432 L K (r v)
    let C := 3 * Cr / 100000 + (4 * (K / L) + 10 : ℕ)
    (0 : ℝ) ≤ C ∧ 0 < cr / (200000 * (L : ℝ)) ∧
    ∀ᶠ v in atTop,
      L * rt v ≤ R v ∧ rt v ≤ R v / L ∧
      cr / (200000 * (L : ℝ)) * v^2 ≤ (rt v : ℝ) ∧
      (D v : ℝ) ≤ C * v^2 ∧
      3 * (R v / L) + 4 * (K / L) + 10 ≤ D v ∧
      ((D v + 1 + 3 + (2 * L + 2 * K + 4) / L : ℕ) : ℝ) ≤ (4/5 : ℝ) * r v ∧
      ((D v + 1 + 6 : ℕ) : ℝ) ≤ (4/5 : ℝ) * r v := by
  intro R rt D C
  let Q : ℝ := (4 * (K / L) + 10 : ℕ)
  let P : ℝ := ((1 + 3 + (2 * L + 2 * K + 4) / L : ℕ) : ℝ) + 7
  have hLc : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hCeq : C = 3 * Cr / 100000 + Q := rfl
  refine ⟨by rw [hCeq]; positivity, by positivity, ?_⟩
  filter_upwards [hr, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (400000 * (L : ℝ) / cr),
    eventually_ge_atTop (2 * (Q + P) / cr)] with v hv hv1 hv2 hv3
  have hv0 : 0 ≤ v := by linarith
  have hvSq : v ≤ v^2 := by nlinarith only [mul_nonneg hv0 (sub_nonneg.mpr hv1)]
  have hvSq1 : 1 ≤ v^2 := hv1.trans hvSq
  have hrv : 0 ≤ r v := (by positivity : 0 ≤ cr * v^2).trans hv.1
  obtain ⟨hR, hrt, hu, hl⟩ := actualOldNativeOriginalCutoffFloor432 L hL (r v) hrv
  have hLarge : 400000 * (L : ℝ) ≤ cr * v^2 := by
    have hh := (div_le_iff₀ hc).mp hv2
    exact (by simpa [mul_comm] using hh : 400000 * (L : ℝ) ≤ cr * v).trans
      (mul_le_mul_of_nonneg_left hvSq hc.le)
  have hcost : 2 * (Q + P) ≤ r v := by
    have hh := (div_le_iff₀ hc).mp hv3
    exact ((by simpa [mul_comm] using hh : 2 * (Q + P) ≤ cr * v).trans
      (mul_le_mul_of_nonneg_left hvSq hc.le)).trans hv.1
  have hlow : cr / (200000 * (L : ℝ)) * v^2 ≤ (rt v : ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 200000 * (L : ℝ))).2
    nlinarith only [hl, hv.1, hLarge]
  have hD : (D v : ℝ) = 3 * (rt v : ℝ) + Q := by
    dsimp [D, rt, Q, actualOldNativeOriginalWeakBall432]
    push_cast
    ring
  have hDu : (D v : ℝ) ≤ 3 * r v / 100000 + Q := by
    rw [hD]
    linarith only [hu]
  have hDupper : (D v : ℝ) ≤ C * v^2 := by
    rw [hCeq]
    nlinarith only [hDu, hv.2, mul_le_mul_of_nonneg_left hvSq1 hQ]
  have hf : ((D v + 1 + 3 + (2 * L + 2 * K + 4) / L : ℕ) : ℝ) ≤ (D v : ℝ) + P := by
    dsimp [P]
    push_cast
    linarith
  have hn : ((D v + 1 + 6 : ℕ) : ℝ) ≤ (D v : ℝ) + P := by
    dsimp [P]
    push_cast
    linarith [show (0 : ℝ) ≤ (( (2 * L + 2 * K + 4) / L : ℕ) : ℝ) by positivity]
  refine ⟨hR, hrt, hlow, hDupper, le_rfl, ?_, ?_⟩
  · exact hf.trans (by linarith only [hDu,hcost,hrv])
  · exact hn.trans (by linarith only [hDu,hcost,hrv])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalCutoffFloor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalCutoffSchedule432
