import NativeFlow.Track

/-! Endpoint factors smaller than every inverse power of the lattice spacing. Constants may depend on the fixed label and word. -/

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
variable {f g : ℕ → ℝ}

structure Subpower (tr : Trajectory) (f : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ f n
  bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, f n ≤ C * tr.a n ^ (-ε)

theorem constant (tr : Trajectory) {c : ℝ} (h : 0 ≤ c) : Subpower tr (fun _ => c) := by
  refine ⟨fun _ => h,fun ε u => ?_⟩
  obtain ⟨B,hB⟩ := tr.a_lim.bddAbove_range
  have b : 0 < B := (tr.a_pos 0).trans_le (hB (mem_range_self _))
  refine ⟨c * B ^ ε,by positivity,fun n => ?_⟩
  rw [Real.rpow_neg (tr.a_pos n).le,← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (tr.a_pos n) _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (tr.a_pos n).le (hB (mem_range_self n)) u.le) h

theorem Subpower.mul (a : Subpower tr f) (b : Subpower tr g) :
    Subpower tr (fun n => f n * g n) := by
  refine ⟨fun n => mul_nonneg (a.nonneg n) (b.nonneg n),fun ε h => ?_⟩
  obtain ⟨C,c,u⟩ := a.bound _ (half_pos h)
  obtain ⟨D,d,v⟩ := b.bound _ (half_pos h)
  refine ⟨C * D,mul_nonneg c d,fun n => ?_⟩
  refine (mul_le_mul (u n) (v n) (b.nonneg n) ((a.nonneg n).trans (u n))).trans ?_
  rw [mul_mul_mul_comm,← Real.rpow_add (tr.a_pos n),← neg_add,add_halves]

theorem Subpower.power (a : Subpower tr f) (k : ℕ) :
    Subpower tr (fun n => f n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using constant tr (show (0:ℝ) ≤ 1 by norm_num)
  | succ k ih => simpa only [pow_succ] using ih.mul a

theorem Subpower.below (a : Subpower tr f) (b : ∀ n, 0 ≤ g n) (e : ∀ n, g n ≤ f n) :
    Subpower tr g := by
  refine ⟨b,fun ε h => ?_⟩
  obtain ⟨C,c,u⟩ := a.bound _ h
  exact ⟨C,c,fun n => (e n).trans (u n)⟩

end NativeBound

#print axioms NativeBound.constant
#print axioms NativeBound.Subpower.mul
#print axioms NativeBound.Subpower.power
#print axioms NativeBound.Subpower.below
