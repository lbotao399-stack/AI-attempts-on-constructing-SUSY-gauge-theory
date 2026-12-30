import VacuumStress.Resolution

/-! The same vacuum-vector criterion for a fixed observation operator or an increasing energy window. There is no joint rate in the column index. -/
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
variable {U : SpinStress V} {K : TensorBasis V} {z : ℕ → Momentum}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (he : ∀ x y, SingleParity F false (U x y)) (hd : F.stressConserved U)
    (cover : pointLabels C) (hz : DenseRange z)

def observed (C : MultipletChart Z F) (U : SpinStress V)
    (K : TensorBasis V) (z : ℕ → Momentum) (D : ℕ → H →L[ℂ] H) : Prop :=
  ∀ (p : Bool) (k : K.L.indices) (j : HookIdx) (i : ℕ) (ε : ℝ), 0 < ε →
    ∀ N : ℕ, ∃ n ≥ N, ‖D n (sample C U (C.label p (K.basis k)) j (z i) n)‖ < ε

variable {D : ℕ → H →L[ℂ] H}

omit [MeasurableSpace Λ] in
theorem cut_of_observed (hD : resolves J D) (h : observed C U K z D) :
    cutTests C U K z := by
  intro p k j i m ε hε N
  obtain ⟨A,hA⟩ := hD m
  obtain ⟨r,hr⟩ := eventually_atTop.1 hA
  have hp : 0 < ‖A‖ + 1 := by positivity
  obtain ⟨n,hn,hn'⟩ := h p k j i (ε / (‖A‖ + 1)) (div_pos hε hp) (max N r)
  refine ⟨n,(le_max_left _ _).trans hn,?_⟩
  rw [← hr n ((le_max_right _ _).trans hn),ContinuousLinearMap.mul_apply]
  apply (A.le_opNorm _).trans_lt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)) ((lt_div_iff₀' hp).mp hn')

include P he hd in
theorem observe_zero (h : C.translationLimit U) : observed C U K z D := by
  intro p k j i ε hε N
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (clearance (z i))))).exists
  refine ⟨n,hn,?_⟩
  rw [vacuum_zero P he hd h _ _ hn',map_zero,norm_zero]
  exact hε

include P he hd cover hz in
theorem observed_iff (hD : resolves J D) :
    observed C U K z D ↔ C.translationLimit U :=
  ⟨fun test => from_cuts P he hd cover hz (cut_of_observed hD test),observe_zero P he hd⟩

#print axioms XuGap.VacuumStress.observed
#print axioms XuGap.VacuumStress.cut_of_observed
#print axioms XuGap.VacuumStress.observe_zero
#print axioms XuGap.VacuumStress.observed_iff

end XuGap.VacuumStress
