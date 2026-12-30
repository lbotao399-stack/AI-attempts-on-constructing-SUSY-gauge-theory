import VacuumStress.Window

/-! Vacuum-only tests in the native time window. At each center the wall radius and the shrinking radius index are the same integer. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000

open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (cover : pointLabels C) {K : TensorBasis V}
    {z : ℕ → Momentum} (hz : DenseRange z)

def vacuumTests (C : MultipletChart Z F) (κ : ℝ)
    (K : TensorBasis V) (z : ℕ → Momentum) (D : ℕ → H →L[ℂ] H) : Prop :=
  ∀ (p : Bool) (k : K.L.indices) (j : HookIdx) (i : ℕ) (ε : ℝ), 0 < ε →
    ∀ N : ℕ, ∃ n ≥ N, ‖D n (defect C κ (C.label p (K.basis k)) j (z i) n)‖ < ε

include P in
theorem cleared_zero {κ : ℝ} (h : weakNormalization C κ)
    (a : ι) (j : HookIdx) {x : Momentum} {n : ℕ} (hn : clearance x < (n:ℝ)) :
    defect C κ a j x n = 0 := by
  rw [defect_eq (labels_parity P.label) κ a j hn]
  exact vacuum_zero P (fun i l t => fz_even F κ t i l) (normalized_conservation κ)
    ((current_limit_iff P κ).mpr h) _ _ hn

include P cover hz in
theorem tests_iff (κ : ℝ) {D : ℕ → H →L[ℂ] H} (hD : resolves J D) :
    vacuumTests C κ K z D ↔ weakNormalization C κ := by
  constructor
  · intro h
    apply (current_limit_iff P κ).mp
    apply (observed_iff (K:=K) P (fun i l t => fz_even F κ t i l)
      (normalized_conservation κ) cover hz hD).mp
    intro p k j i ε hε N
    obtain ⟨r,hr⟩ := eventually_atTop.1
      (defect_eventual (labels_parity P.label) κ (C.label p (K.basis k)) j (z i))
    obtain ⟨n,hn,he⟩ := h p k j i ε hε (max r N)
    refine ⟨n,(le_max_right _ _).trans hn,?_⟩
    rw [← hr n ((le_max_left _ _).trans hn)]
    exact he
  · intro h p k j i ε hε N
    obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (clearance (z i))))).exists
    refine ⟨n,hn,?_⟩
    rw [cleared_zero P h _ _ hn',map_zero,norm_zero]
    exact hε

#print axioms XuGap.VacuumStress.vacuumTests
#print axioms XuGap.VacuumStress.cleared_zero
#print axioms XuGap.VacuumStress.tests_iff

end XuGap.VacuumStress
