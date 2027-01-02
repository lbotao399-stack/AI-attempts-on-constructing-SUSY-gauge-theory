import HeldChart.Window

/-! The old and new readings are on the same realized links. Positions use all and only the coordinates of the held edges. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

variable {J ι : Type} [Fintype J] [Fintype ι] (coord : J × Fin 3 ≃ ι)

variable [DecidableEq J] {E : Type}
    (s : Finset J) (u : E) (U : E → J → SU2) (a : E → J → Fin 3 → ℝ) {g : ℝ}
    {S : Set (ι → ℝ)}

variable (hg : 0 < g) (bound : domain coord s u a g S)

def argument (g : ℝ) (z : S) (w : E) := moving coord s u U a g w z.val

def basepoint (g : ℝ) (z : ι → ℝ) (i : J) := a u i + g • blocks coord z i

def haar (g : ℝ) (z : S) (i : s) (w : E) :=
  density (translation (relative u U w i.val) (basepoint coord u a g z.val i.val))

omit [Fintype J] in
include hg bound in
theorem original_argument (z : S) : argument coord s u U a g z u = z.val := by
  apply (blocks coord).injective
  funext i
  rw [argument,moving,change_apply,row]
  split
  next hi =>
    rw [relative,mul_inv_cancel]
    exact shift_identity hg _ _ (safe (bound _ z.property i hi))
  rfl

omit [Fintype J] [DecidableEq J] in
include bound in
theorem original_haar (z : S) (i : s) :
    haar coord s u U a g z i u = density (basepoint coord u a g z.val i.val) := by
  rw [haar,relative,mul_inv_cancel,translation,mul_one]
  exact congrArg density (safe (bound _ z.property i.val i.property)).1

omit [Fintype J] in
include hg in
theorem held_argument {w : E} (z : S)
    (good : active coord s g (a u) (relative u U w) z.val) (i : J) (hi : i ∈ s) :
    link (a w i + g • blocks coord (argument coord s u U a g z w) i) * U w i =
      link (basepoint coord u a g z.val i) * U u i := by
  rw [argument,moving,retained coord s _ _ _ hg hi]
  exact held_link _ _ (good i hi)

omit [Fintype J] in
theorem free_argument (z : S) (w : E) (i : J) (hi : i ∉ s) :
    blocks coord (argument coord s u U a g z w) i = blocks coord z.val i :=
  unchanged coord s _ _ _ hi _

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.argument
#print axioms XuGap.HeldChart.basepoint
#print axioms XuGap.HeldChart.haar
#print axioms XuGap.HeldChart.original_argument
#print axioms XuGap.HeldChart.original_haar
#print axioms XuGap.HeldChart.held_argument
#print axioms XuGap.HeldChart.free_argument
