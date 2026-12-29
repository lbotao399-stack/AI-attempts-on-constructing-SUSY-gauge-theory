import PhysicalSelection.BarGraph
import PhysicalSelection.PhysicalLinear

/-! Lower the two physical spinors before making the bounded central
read. The primary conjugate row uses the original adjoint label. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 5400000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 1800000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
    RawPair.ug RawPair.um RawPair.uf
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    {C : CommonRead F S ξ}
    {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {J : JointSpectrum H}
    {U : Type} [AddCommGroup U] [Module ℂ U] {K : OriginalU11RawFlux851 (V := U) J}
    {Z : ContinuumFields J.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 J}
    {b : Fin 2 → Module.End ℂ W} {lam : ℂ} {q : Fin 2 → Module.End ℂ W} {c : ℂ}
    {T : ThinAction F (originalFZLowerQ851 b lam c) (originalFZLowerBar851 q c)}

    (R : PhysicalPair C K Z M q c T)

variable (conjugate : ∀ i p w, originalU11PointHeatMatrix851 K (M (p,w))
  (M (!p,originalPrimaryAdjointLabel851 b lam c i w)) p (K.bar i) (K.q i))

include R in
omit [FiniteDimensional ℂ E] in
theorem PhysicalPair.negative (p : Bool) (w : W) (n : ℕ) :
    (M (p,-w)).matrix (originalWordHeatTime851 n) = -(M (p,w)).matrix (originalWordHeatTime851 n) := by
  simpa only [neg_one_smul] using R.scale p w (-1) _ (originalWordHeatTime_pos851 n)

include R conjugate in
omit [FiniteDimensional ℂ E] in
theorem PhysicalPair.left (i : Fin 2) (p : Bool) (w : W) :
    SmoothHeatWard (M (p,w)) (M (!p,originalFZLowerQ851 b lam c i w))
      (Z.susy.Q i) (Z.susy.bar i) p := by
  rw [R.frame]
  fin_cases i
  · exact secondary_smooth_ward K _ _ p 1 (conjugate 1 p w)
  · refine (secondary_smooth_ward K _ _ p 0 (conjugate 0 p w)).neg (fun n => ?_)
    rw [← R.negative]
    simp [originalFZLowerQ851,originalPrimaryAdjointLabel851,LinearMap.smul_apply]

include R in
omit [FiniteDimensional ℂ E] in
theorem PhysicalPair.right (i : Fin 2) (p : Bool) (w : W) :
    SmoothHeatWard (M (p,w)) (M (!p,originalFZLowerBar851 q c i w))
      (Z.susy.bar i) (Z.susy.Q i) p := by
  rw [R.frame]
  fin_cases i
  · exact primary_smooth_ward K _ _ p 1 (R.ward 1 p w)
  · refine (primary_smooth_ward K _ _ p 0 (R.ward 0 p w)).neg (fun n => ?_)
    rw [← R.negative]
    simp [originalFZLowerBar851,LinearMap.smul_apply]

#print axioms XuGap.NativeSchwartz.PhysicalPair.negative
#print axioms XuGap.NativeSchwartz.PhysicalPair.left
#print axioms XuGap.NativeSchwartz.PhysicalPair.right
end XuGap.NativeSchwartz
