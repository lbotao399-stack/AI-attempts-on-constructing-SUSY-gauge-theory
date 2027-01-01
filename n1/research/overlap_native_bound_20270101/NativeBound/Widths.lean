import NativeBound.Logarithm

/-! The literal ceiling of the square of the logarithm in Columns (1) works at all levels of a decreasing mesh. -/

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
variable {x : ℝ}

def window (m : Antitone tr.a) (p : 1 < x) : Width where
  b := fun s => ⌈(Real.log (reference tr x s))^2⌉₊
  pos := fun s => Nat.ceil_pos.mpr
    (pow_pos (Real.log_pos (p.trans_le (start_le m x s))) _)

theorem growing (m : Antitone tr.a) (p : 1 < x) :
    Monotone (window m p).b := by
  intro j k e
  have s := p.trans_le (start_le m x j)
  exact Nat.ceil_mono (pow_le_pow_left₀ (Real.log_nonneg s.le)
    (Real.log_le_log (zero_lt_one.trans s) (reference_mono m x e)) _)

theorem width (m : Antitone tr.a) (p : 1 < x) :
    Subpower tr (fun k => ((window m p).b k : ℝ)) := by
  refine (((reference_cost m (zero_le_one.trans p.le)).power 2).add
    (constant tr (show (0:ℝ) ≤ 1 by norm_num))).below (fun _ => Nat.cast_nonneg _) ?_
  intro k
  have z := p.trans_le (start_le m x k)
  have l : Real.log (reference tr x k) ≤ reference tr x k :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans z)).trans (sub_le_self _ zero_le_one)
  exact (Nat.ceil_lt_add_one (sq_nonneg (Real.log (reference tr x k)))).le.trans
    (add_le_add_right (pow_le_pow_left₀ (Real.log_nonneg z.le) l 2) _)

theorem ratio_ge (m : Antitone tr.a) (s : ℕ) : 1 ≤ ratioAt tr s :=
  (one_le_div (tr.a_pos _)).mpr (m (Nat.le_succ _))

end NativeBound

#print axioms NativeBound.growing
#print axioms NativeBound.width
#print axioms NativeBound.ratio_ge
