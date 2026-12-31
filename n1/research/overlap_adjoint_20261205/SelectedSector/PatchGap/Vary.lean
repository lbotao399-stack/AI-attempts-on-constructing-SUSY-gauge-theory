import PatchGap.Color
import HeldChart.Basis

/-! Perturb the stored positive link on the left in a genuine SU(2) configuration. The same positive coordinate occurs at every visit to that link. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

def impulse (z : Coordinate n) (e : Link n) : Mat2 :=
  if e = z.1 then colorBasis z.2 else 0

def vary (V : Config n) (z : Coordinate n) (s : ℝ) : Config n :=
  fun e => if e = z.1 then HeldChart.link (Pi.single z.2 s) * V e else V e

theorem single_lie (c : Fin 3) (s : ℝ) :
    HeldChart.lie (Pi.single c s) = s • colorBasis c := by
  change (∑ i, ((Pi.single c s : Fin 3 → ℝ) i) • colorBasis i) = _
  rw [Finset.sum_eq_single c]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  simp

theorem vary_matrix (V : Config n) (z : Coordinate n) (s : ℝ) (e : Link n) :
    fundamental (vary V z s e) = exp (s • impulse z e) * fundamental (V e) := by
  by_cases h : e = z.1
  · rw [vary,if_pos h,impulse,if_pos h,← single_lie,← HeldChart.link_value]
    rfl
  simp [vary,impulse,h]

theorem vary_zero (V : Config n) (z : Coordinate n) : vary V z 0 = V := by
  funext e
  apply ActualSU2HaarU01.mat_injective
  change fundamental (vary V z 0 e) = fundamental (V e)
  rw [vary_matrix,zero_smul,exp_zero,one_mul]

theorem inverse_matrix (V : Config n) (z : Coordinate n) (s : ℝ) (e : Link n) :
    star (fundamental (vary V z s e)) =
      star (fundamental (V e)) * exp (s • (-impulse z e)) := by
  have h : star (impulse z e) = -impulse z e := by
    unfold impulse
    split <;> simp [colorBasis_skew]
  rw [vary_matrix,star_mul,star_exp,star_smul,star_trivial s,h]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.impulse
#print axioms XuGap.PatchGap.vary
#print axioms XuGap.PatchGap.single_lie
#print axioms XuGap.PatchGap.vary_matrix
#print axioms XuGap.PatchGap.vary_zero
#print axioms XuGap.PatchGap.inverse_matrix
