import NativeBound.Early

/-! Absorb a level dependent price into a telescoping ratio with any positive allowance. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}

theorem telescope (tr : Trajectory) (N s : ℕ) :
    ratioAt tr s * (tr.a (s+1) / tr.a N) = tr.a s / tr.a N := by
  rw [ratioAt,← mul_div_assoc,div_mul_cancel₀ _ (tr.a_pos _).ne']

theorem charge_price {B C : ℕ → ℝ} {ε x : ℝ}
    (b : 2 * C s * B (s+1) ≤ B s * ratioAt tr s ^ ε) (p : 0 ≤ x) :
    B (s+1) * (tr.a (s+1) / tr.a N) ^ ((d:ℝ)/2 + ε) *
        (ratioAt tr s ^ ((d:ℝ)/2) * (2 * C s * x)) ≤
      B s * (tr.a s / tr.a N) ^ ((d:ℝ)/2 + ε) * x := by
  have u := div_pos (tr.a_pos (s+1)) (tr.a_pos N)
  have v := ratio_pos tr s
  rw [← telescope tr N s,Real.mul_rpow v.le u.le,Real.rpow_add v]
  calc
    _ = 2 * C s * B (s+1) *
        ((tr.a (s+1) / tr.a N) ^ ((d:ℝ)/2 + ε) * ratioAt tr s ^ ((d:ℝ)/2) * x) := by ring
    _ ≤ B s * ratioAt tr s ^ ε *
        ((tr.a (s+1) / tr.a N) ^ ((d:ℝ)/2 + ε) * ratioAt tr s ^ ((d:ℝ)/2) * x) :=
      mul_le_mul_of_nonneg_right b (by positivity)
    _ = _ := by ring

end NativeBound

#print axioms NativeBound.telescope
#print axioms NativeBound.charge_price
