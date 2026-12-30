import VacuumStress.Translations

/-! Recover the Cartesian momentum term from the four bispinor derivatives. This avoids a polynomial membership assumption on momentum. -/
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

theorem chart_momentum (C : MultipletChart Z F) (p : Bool) (v : V)
    {g : SpaceTest} (hg : HasCompactSupport ⇑g) (j : HookIdx) :
    probeWord (Z.fields.smear (C.label p v) g).act (Z.fields.susy.P j) ∈
      polynomials Z.fields := by
  let A := (Z.fields.smear (C.label p v) g).act
  let L : Module.End ℂ (Module.End ℂ J.resolution.smooth) :=
    Complex.I • (LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A)
  change L (Z.fields.susy.P j) ∈ _
  rw [← pauliRead_bispinor Z.fields.susy.P j,pauliRead_map]
  apply pauli_mem j
  intro r
  change probeWord A (bispinor Z.fields.susy.P r.1 r.2) ∈ _
  unfold A
  rw [moment_action C _ _ p v hg]
  exact smear_polynomial Z _ hg

theorem raised_mem (C : MultipletChart Z F) (p : Bool) (v : V)
    {g : SpaceTest} (hg : HasCompactSupport ⇑g) (j : HookIdx) :
    probeWord (Z.fields.smear (C.label p v) g).act (Z.fields.raisedP j) ∈
      polynomials Z.fields := by
  unfold ContinuumFields.raisedP
  split
  · exact chart_momentum C p v hg j
  · rw [map_neg]
    exact Submodule.neg_mem _ (chart_momentum C p v hg j)

theorem compact_stress (C : MultipletChart Z F) (U : SpinStress V) (j : HookIdx)
    {t : ℝ} (ht : 1 ≤ t) :
    C.stressTwo U j 0 (fixedProfile t) ∈ polynomials Z.fields := by
  rw [MultipletChart.stressTwo,C.onHooks_sample _ (fixedProfile_compact ht)]
  exact Submodule.add_mem _ (smear_polynomial Z _ (realSpaceTest_compact _ _))
    (smear_polynomial Z _ (realSpaceTest_compact _ _))

theorem chart_error (C : MultipletChart Z F) (U : SpinStress V) (p : Bool) (v : V)
    {g : SpaceTest} (hg : HasCompactSupport ⇑g) (j : HookIdx) {t : ℝ} (ht : 1 ≤ t) :
    probeWord (Z.fields.smear (C.label p v) g).act (wallError C U j t) ∈
      polynomials Z.fields := by
  rw [wallError,map_sub]
  refine Submodule.sub_mem _ ?_ (raised_mem C p v hg j)
  rw [probeWord_apply]
  have hA := smear_polynomial Z (C.label p v) hg
  have hB := compact_stress C U j ht
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (polynomial_mul hB hA) (polynomial_mul hA hB))

#print axioms XuGap.VacuumStress.chart_momentum
#print axioms XuGap.VacuumStress.raised_mem
#print axioms XuGap.VacuumStress.compact_stress
#print axioms XuGap.VacuumStress.chart_error

end XuGap.VacuumStress
