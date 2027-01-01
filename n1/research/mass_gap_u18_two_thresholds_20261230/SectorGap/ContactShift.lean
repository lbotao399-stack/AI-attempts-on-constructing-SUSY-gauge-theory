import SectorGap.ContactLinear
import LatticeMove.Shift

/-!
# A single covariant difference has no on-site contraction

The argument keeps the Wilson seam factors. Only the support
of the shift is used. It works also on a two-site circle.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered
namespace SectorGap.LocalOrder
variable {n : ℕ} [NeZero n]

theorem moves (hn : 2 ≤ n) (x : Site n) (μ : Fin 4) : advance x μ ≠ x := by
  intro e
  have a := congrArg (fun y => (coord y μ).val) e
  change (coord (advance x μ) μ).val = (coord x μ).val at a
  rw [LatticeMove.coord_advance,if_pos rfl,Fin.val_add,Fin.val_one',
    Nat.mod_eq_of_lt (show 1 < n from hn)] at a
  have b := (coord x μ).isLt
  by_cases h : (coord x μ).val + 1 < n
  · rw [Nat.mod_eq_of_lt h] at a
    omega
  have c : (coord x μ).val + 1 = n := by omega
  rw [c,Nat.mod_self] at a
  omega

theorem shifted (hn : 2 ≤ n) (U : Config n) (μ : Fin 4) (i j : Slot n) (h : j.1 = i.1) :
    shift U μ i j = 0 := by
  apply if_neg
  exact fun e => moves hn i.1 μ (e.1.symm.trans h)

theorem derivative (hn : 2 ≤ n) (U : Config n) (μ : Fin 4) (i j : Slot n) (h : j.1 = i.1) :
    spinDiffs U [μ] i j = 0 := by
  change (wilsonDiff U μ * 1) i j = 0
  rw [mul_one,wilsonDiff,Matrix.smul_apply,Matrix.sub_apply,Matrix.star_apply,
    shifted hn U μ i j h,shifted hn U μ j i h.symm,star_zero,sub_zero,smul_zero]

theorem bare (U : Config n) (i : Slot n) :
    row (spinDiffs U [] i) = FreeAlgebra.ι ℂ i := by
  simp [row,spinDiffs,Matrix.one_apply,ite_smul]

theorem fixed (U : Config n) (x : Site n) (p : Factor) :
    order (factorAt U x p) = factorAt U x p := by
  rcases p with ⟨(_ | _),a⟩
  · simp only [factorAt,Algebra.algebraMap_eq_smul_one,map_smul,empty]
  exact one_row _

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.moves
#print axioms SectorGap.LocalOrder.shifted
#print axioms SectorGap.LocalOrder.derivative
#print axioms SectorGap.LocalOrder.bare
#print axioms SectorGap.LocalOrder.fixed
