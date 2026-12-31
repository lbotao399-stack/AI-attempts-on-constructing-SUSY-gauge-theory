import HeldChart.Hard

/-! The fixed data determine the original Gaussian position on the chosen logarithm sheet. The inverse sees no unheld mean or copy. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set

variable {J ι E : Type} [Fintype J] [Fintype ι] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : J × Fin 3 ≃ ι) (s : Finset J) (u : E) (U : E → J → SU2)
    (a : E → J → Fin 3 → ℝ) {g : ℝ} {S : Set (ι → ℝ)}
    {K : ℕ} {t D B C R : ℝ}

variable (hg : 0 < g) (hc : ∀ i, ContinuousAt (fun w => U w i) u)

def decode (g : ℝ) (x : (s → SU2) × ({i // i ∉ s} → Fin 3 → ℝ)) :=
  (blocks coord).symm fun i =>
    if hi : i ∈ s then g⁻¹ • (logarithm (fundamental (x.1 ⟨i,hi⟩ * (U u i)⁻¹)) - a u i)
    else x.2 ⟨i,hi⟩

def sheet (g : ℝ) (w : E) (y : ι → ℝ) : Prop :=
  ∀ i ∈ s, logarithm (fundamental (link (basepoint coord w a g y i))) =
    basepoint coord w a g y i

omit [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hg in
theorem decode_inputs (w : E) (y : ι → ℝ) (hy : sheet coord s a g w y) :
    decode coord s w U a g (inputs coord s U a g w y) = y := by
  apply (blocks coord).injective
  rw [decode,ContinuousLinearEquiv.apply_symm_apply]
  funext i
  split
  next hi =>
    simp only [inputs,mul_inv_cancel_right,hy _ hi]
    rw [basepoint,add_sub_cancel_left,
      inv_smul_smul₀ hg.ne']
  rfl

omit [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem central_sheet (bound : domain coord s u a g S) (z : S) : sheet coord s a g u z.val :=
  fun i hi => (safe (bound _ z.property i hi)).1

omit [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hg in
theorem new_sheet {w : E} (z : S) (e : active coord s g (a u) (relative u U w) z.val) :
    sheet coord s a g w (argument coord s u U a g z w) := by
  intro i hi
  rw [basepoint,argument,moving,retained coord s _ _ _ hg hi,(held_near (e i hi).2.1).self_of_nhds]
  rfl

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.decode
#print axioms XuGap.HeldChart.sheet
#print axioms XuGap.HeldChart.decode_inputs
#print axioms XuGap.HeldChart.central_sheet
#print axioms XuGap.HeldChart.new_sheet
