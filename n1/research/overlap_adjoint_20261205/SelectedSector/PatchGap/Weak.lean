import PatchGap.Pair
import PatchGap.Letter

/-! Uniform two-orientation control from a bound on each positive matrix in the copied chart. The matrix norm here is the induced maximum-row-sum norm. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

variable {t : ℝ} {V : Config n} {p : List (Link n × Bool)}

def adj : Mat2 →L[ℝ] Mat2 :=
  LinearMap.toContinuousLinearMap {
    toFun M := star M
    map_add' M N := star_add M N
    map_smul' s M := by rw [star_smul,star_trivial s]; rfl }

def size {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) := ‖L‖

theorem bounded {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) : ‖L x‖ ≤ size L * ‖x‖ := L.le_opNorm _

def flipCost := max 1 (size (E := Mat2) (F := Mat2) adj)
def basisCost := ∑ i : Fin 3, ‖colorBasis i‖
def unitCost := 2*(1+basisCost)

theorem flip_le : 1 ≤ flipCost := le_max_left _ _
theorem basis_nn : 0 ≤ basisCost := Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem impulse_le (z : Coordinate n) (e : Link n) : ‖impulse z e‖ ≤ basisCost := by
  unfold impulse
  split
  · exact Finset.single_le_sum (f := fun i => ‖colorBasis i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ z.2)
  rw [norm_zero]
  exact basis_nn

def Weak (V : Config n) (p : List (Link n × Bool)) (t : ℝ) :=
  ∀ e ∈ p, ‖fundamental (V e.1)-1‖ ≤ t

theorem inverse_error {M : Mat2} (h : ‖M-1‖ ≤ t) :
    ‖star M-1‖ ≤ flipCost*t := by
  have b : ‖star (M-1)‖ ≤ size (E := Mat2) (F := Mat2) adj * ‖M-1‖ :=
    bounded (E := Mat2) (F := Mat2) adj _
  rw [star_sub,star_one] at b
  exact b.trans (mul_le_mul (le_max_right _ _) h (norm_nonneg _) (zero_le_one.trans flip_le))

theorem value_error (e : Link n × Bool) (h : ‖fundamental (V e.1)-1‖ ≤ t) :
    ‖value V e - 1‖ ≤ flipCost*t := by
  unfold value
  split
  · exact h.trans (le_mul_of_one_le_left ((norm_nonneg _).trans h) flip_le)
  exact inverse_error h

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.adj
#print axioms XuGap.PatchGap.size
#print axioms XuGap.PatchGap.bounded
#print axioms XuGap.PatchGap.flipCost
#print axioms XuGap.PatchGap.basisCost
#print axioms XuGap.PatchGap.unitCost
#print axioms XuGap.PatchGap.flip_le
#print axioms XuGap.PatchGap.basis_nn
#print axioms XuGap.PatchGap.impulse_le
#print axioms XuGap.PatchGap.Weak
#print axioms XuGap.PatchGap.inverse_error
#print axioms XuGap.PatchGap.value_error
