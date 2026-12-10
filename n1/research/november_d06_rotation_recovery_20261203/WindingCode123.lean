import Mathlib.Data.List.Sublists
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace D06R123Code
abbrev G := BitVec 3
def tot : List G → G
| [] => 0
| a::xs => a ^^^ tot xs

def compressible (xs : List G) : Bool :=
  xs.sublists.any (fun ys => decide (ys.length ≤ 3) && (tot ys == tot xs))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem four_vectors : ∀ a b c d : G, compressible [a,b,c,d] = true := by decide

theorem decode_compressible (xs : List G) (h : compressible xs = true) :
    ∃ ys : List G, ys.Sublist xs ∧ ys.length ≤ 3 ∧ tot ys = tot xs := by
  unfold compressible at h
  simpa [List.any_eq_true] using h

-- Arbitrary many reset differences preserve their exact three-bit total using ≤3 INPUT positions.
theorem three_position_reset (xs : List G) :
    ∃ ys : List G, ys.Sublist xs ∧ ys.length ≤ 3 ∧ tot ys = tot xs := by
  induction xs with
  | nil => exact ⟨[], List.Sublist.refl _, by decide, rfl⟩
  | cons a xs ih =>
    obtain ⟨ys,hsub,hlen,hs⟩ := ih
    cases ys with
    | nil => exact ⟨[a], hsub.cons_cons a, by norm_num, by simp [tot, ←hs]⟩
    | cons b rest =>
      cases rest with
      | nil => exact ⟨[a,b], hsub.cons_cons a, by norm_num, by simp [tot, ←hs]⟩
      | cons c tail =>
        cases tail with
        | nil => exact ⟨[a,b,c], hsub.cons_cons a, by norm_num, by simp [tot, ←hs]⟩
        | cons d tt =>
          cases tt with
          | nil =>
            obtain ⟨zs,hz,hn,he⟩ := decode_compressible _ (four_vectors a b c d)
            exact ⟨zs,hz.trans (hsub.cons_cons a),hn,he.trans (by simp [tot,←hs])⟩
          | cons e ee => simp at hlen; omega

theorem modal_weight (p q : ℝ) (hp : 1/8 ≤ p) (hq : 0 ≤ q) :
    q/p ≤ 8*q := by
  rw [div_le_iff₀ (by linarith : (0:ℝ)<p)]
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hp)]

theorem closure_no_floor (z y tail : ℝ) (hz : 0<z) (hy : y ≤ z) (ht : 0 ≤ tail) :
    y*tail/z ≤ tail := by
  rw [div_le_iff₀ hz,mul_comm tail z]
  exact mul_le_mul_of_nonneg_right hy ht

theorem light_ratio (u j : ℝ) (hj : 512*u ≤ j) (hjp : 0 < j) :
    3*(32*u)/j ≤ 3/16 := by
  rw [div_le_iff₀ hjp]
  linarith

#print axioms four_vectors
#print axioms decode_compressible
#print axioms three_position_reset
#print axioms modal_weight
#print axioms closure_no_floor
#print axioms light_ratio
end D06R123Code
