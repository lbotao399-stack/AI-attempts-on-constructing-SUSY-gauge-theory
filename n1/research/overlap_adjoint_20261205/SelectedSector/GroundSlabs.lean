import SelectedSector.SlabAdjoint

/-! At fixed nonzero width every point in the support reads
the same ground matrix element. The reflected pair is evaluated
before applying the test, avoiding any assumption on its shape. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2300000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

variable [Countable J] {i : Bool × W} {ξ : ℂ}
variable {a : OriginalRealCompactTest} (hc : Chiral R.fields i) (ha : (∫ x, a.val x) = 1)

include hc ha in
theorem Primary.shifted_ground (h : ℕ) (x y : Momentum) {u : H} (hu : S.cut 0 u = u) :
    ⟪u,(Node.mk i 0 0 0).shifted R.M h x ((Node.mk i 0 0 0).shifted R.M h y R.Ω)⟫_ℂ =
      ⟪u,ordered R.fields i a a⟫_ℂ := by
  simp only [Node.shifted,ContinuousLinearMap.mul_apply,step_zero,
    ContinuousLinearMap.one_apply,delay]
  rw [heat_left hu (le_max_right _ _),heat_fixed R.ground (le_max_right _ _),
    heat_twice (le_max_right _ _) (le_max_right _ _)]
  conv_lhs =>
    lhs; rw [←hu]
  conv_rhs =>
    lhs; rw [←hu]
  rw [(S.cut_band 0).hermitian,(S.cut_band 0).hermitian,
    R.two_ground hc (half_pos (originalWordHeatTime_pos851 h))
      (add_nonneg (le_max_right _ _) (le_max_right _ _)) _ _ ha]

include hc ha in
theorem Primary.slab_ground (h k : ℕ) :
    S.cut 0 (slabWord R.M h k R.Ω (originPair i)) =
      S.cut 0 (ordered R.fields i a a) := by
  apply ext_inner_left ℂ
  intro u
  rw [←(S.cut_band 0).hermitian,←(S.cut_band 0).hermitian]
  simp only [originPair,slabWord]
  apply vacuum_average
  intro x
  rw [←ContinuousLinearMap.adjoint_inner_left]
  apply vacuum_average
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact R.shifted_ground hc ha h x y ((S.cut_band 0).idem _)

include hc ha in
theorem Primary.slab_reverse (h k : ℕ) {u : H} (hu : S.cut 0 u = u) :
    ⟪(R.Ω:H),slabWord R.M h k u (originPair (R.reverseLabel i))⟫_ℂ =
      ⟪ordered R.fields i a a,u⟫_ℂ := by
  simp only [originPair,slabWord]
  apply vacuum_average
  intro x
  rw [R.reverse_shifted]
  apply vacuum_average
  intro y
  rw [R.reverse_shifted]
  simpa only [inner_conj_symm] using
    congrArg conj (R.shifted_ground hc ha h (unshiftTime y) (unshiftTime x) hu)

#print axioms XuGap.SelectedSector.Primary.shifted_ground
#print axioms XuGap.SelectedSector.Primary.slab_ground
#print axioms XuGap.SelectedSector.Primary.slab_reverse
end XuGap.SelectedSector
