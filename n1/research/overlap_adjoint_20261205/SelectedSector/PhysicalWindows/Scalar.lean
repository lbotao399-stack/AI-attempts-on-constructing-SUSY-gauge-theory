import PhysicalWindows.Omitted

/-! Exact discarded scalar action, including the frozen contribution. This identity is pointwise for every original active input. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851 ActualFiniteSU2OverlapU01
variable {n : ℕ} {I F : Type} [Fintype F]
    {W : Windows I (Coordinate n)} {V : Rows (Coordinate n) F}
    {read : F → Finset (Link n)} {live fixed : Finset (Link n)}
    {offset : Coordinate n → ℝ}

def affineEnergy (W : Windows I (Coordinate n)) (V : Rows (Coordinate n) F)
    (u : Coordinate n → ℝ) :=
  ∑ j, (selectedLinearValue W V j u + V.f j)^2

omit [Fintype F] in
theorem held_possible (support : possible V read) :
    possible (held fixed offset V) read := support

theorem retained_square [DecidableEq F] (mask : W.active = activeSet live) (support : possible V read)
    (u : Coordinate n → ℝ) :
    affineEnergy W V u = affineEnergy W (keep live read V) u +
      ∑ j ∈ Finset.univ \ parents live read, (V.f j)^2 := by
  classical
  let f := fun j => (selectedLinearValue W V j u + V.f j)^2
  have s : affineEnergy W (keep live read V) u = ∑ j ∈ parents live read, f j :=
    Finset.sum_coe_sort (parents live read) f
  rw [s,add_comm]
  have k : ∑ j ∈ Finset.univ \ parents live read, (V.f j)^2 =
      ∑ j ∈ Finset.univ \ parents live read, f j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have a := inactive_row mask support (Finset.mem_sdiff.mp hj).2
    simp only [f,selectedLinearValue,a,zero_mul,Finset.sum_const_zero,zero_add]
  rw [k,Finset.sum_sdiff (Finset.subset_univ _)]
  rfl

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.affineEnergy
#print axioms XuGap.PhysicalWindows.held_possible
#print axioms XuGap.PhysicalWindows.retained_square
