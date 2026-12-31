import HeldChart.Return
import WickJets.Velocity

/-! The indices of the held marginal are exactly the three colour coordinates of each held edge, in the original ordering. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set

open WickJets
variable {J ι E : Type} [Fintype J] [Fintype ι] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : J × Fin 3 ≃ ι) (s : Finset J) (u : E) (U : E → J → SU2)
    (a : E → J → Fin 3 → ℝ) {g : ℝ} {S : Set (ι → ℝ)}
    {K : ℕ} {t D B C R : ℝ}

def mask := (s ×ˢ (Finset.univ : Finset (Fin 3))).map coord.toEmbedding

omit [Fintype J] [Fintype ι] [DecidableEq J] in
theorem mask_iff (i : ι) : i ∈ mask coord s ↔ (coord.symm i).1 ∈ s := by
  obtain ⟨⟨j,k⟩,rfl⟩ := coord.surjective i
  simp [mask]

omit [Fintype J] [Fintype ι] [DecidableEq J] in
theorem mask_card : (mask coord s).card = 3*s.card := by
  simp [mask,Nat.mul_comm]

def displacement (g : ℝ) (z : S) (i : ι) (w : E) :=
  let j := (coord.symm i).1
  (translation (relative u U w j) (basepoint coord u a g z.val j) - a w j) (coord.symm i).2

omit [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem centered (bound : domain coord s u a g S) (z : S) (i : ι) (hi : i ∈ mask coord s) :
    displacement coord u U a g z i u = g * z.val i := by
  have e := safe (bound _ z.property _ ((mask_iff coord s i).mp hi))
  simp only [displacement,relative,mul_inv_cancel,translation,mul_one,basepoint,e.1,
    add_sub_cancel_left,Pi.smul_apply,smul_eq_mul,block_apply,Prod.mk.eta,Equiv.apply_symm_apply]

omit [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem held_read (z : S) (w : E) (i : ι) (hi : i ∈ mask coord s) :
    argument coord s u U a g z w i = displacement coord u U a g z i w / g := by
  obtain ⟨⟨j,k⟩,rfl⟩ := coord.surjective i
  have hj : j ∈ s := by simpa using (mask_iff coord s _).mp hi
  rw [← block_apply coord (argument coord s u U a g z w) j k,argument,moving,change_apply,row,if_pos hj]
  simp [shift,displacement,basepoint,div_eq_inv_mul]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.mask
#print axioms XuGap.HeldChart.mask_iff
#print axioms XuGap.HeldChart.mask_card
#print axioms XuGap.HeldChart.displacement
#print axioms XuGap.HeldChart.centered
#print axioms XuGap.HeldChart.held_read
