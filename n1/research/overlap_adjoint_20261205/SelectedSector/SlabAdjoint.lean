import SelectedSector.ReflectedPair

/-! Take the adjoint before integrating. The two time offsets
exchange their signs. No symmetry of the bump under time reversal
is required to evaluate the ground reading. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

variable [Countable J] {i : Bool × W} {ξ : ℂ}

def unshiftTime (x : Momentum) : Momentum := jointVector (-x 0,(splitPosition x).2)

theorem unshiftTime.time (x : Momentum) : unshiftTime x 0 = -x 0 := rfl

theorem unshiftTime.space (x : Momentum) :
    (splitPosition (unshiftTime x)).2 = (splitPosition x).2 := by
  rw [unshiftTime,split_joint]

omit [Countable J] in
theorem Primary.transport_reverse (i : Bool × W) {t : ℝ} (ht : 0 < t) (x : Momentum)
    (u v : H) :
    ⟪u,S.transport x ((R.M (R.reverseLabel i)).matrix t) v⟫_ℂ =
    ⟪S.transport x ((R.M i).matrix t) u,v⟫_ℂ := by
  have e (a b : H) : ⟪a,(R.M (R.reverseLabel i)).matrix t b⟫_ℂ =
      ⟪(R.M i).matrix t a,b⟫_ℂ :=
    (R.adjoint i t ht a b).trans (inner_conj_symm _ _)
  rw [S.transport_apply,S.transport_apply]
  simp only [ContinuousLinearMap.mul_apply]
  rw [S.move_inner,←neg_neg x,←S.move_inner (-x)]
  simp only [neg_neg]
  exact e _ _

omit [Countable J] in
theorem Primary.reverse_shifted (i : Bool × W) (h : ℕ) (x : Momentum) (u v : H) :
    ⟪u,(Node.mk (R.reverseLabel i) 0 0 0).shifted R.M h x v⟫_ℂ =
    ⟪(Node.mk i 0 0 0).shifted R.M h (unshiftTime x) u,v⟫_ℂ := by
  simp only [Node.shifted,step_zero,one_mul,mul_one,ContinuousLinearMap.mul_apply,
    unshiftTime.time,unshiftTime.space,sub_eq_add_neg,neg_neg,delay,originalU06HeatOp851]
  rw [←originalU06Heat_self851 (le_max_right _ _),
    R.transport_reverse i (half_pos (originalWordHeatTime_pos851 h)),
    ←originalU06Heat_self851 (le_max_right _ _)]

#print axioms XuGap.SelectedSector.unshiftTime
#print axioms XuGap.SelectedSector.unshiftTime.time
#print axioms XuGap.SelectedSector.unshiftTime.space
#print axioms XuGap.SelectedSector.Primary.transport_reverse
#print axioms XuGap.SelectedSector.Primary.reverse_shifted
end XuGap.SelectedSector
