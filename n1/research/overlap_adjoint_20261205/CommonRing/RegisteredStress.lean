import CommonRing.RegisteredAnchors
import CommonRing.CurrentStress
import CommonRing.FullStressWard
import XuGap.ActualTaggedCommonEquivDerivative

/-! The conserved stress tensor and the charge of the very same registry.
Use the central element on the physical labels to split the faithful chart. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 4200000
set_option maxRecDepth 5400

variable {H W Λ V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    [AddCommGroup V] [Module ℂ V] {A : CurlLine V} {F : ThinCurrent A}
    {G : ActualRNU18Registry J W Λ} {q bar : Fin 2 → Module.End ℂ W}
    (L : MatrixLabels G.sector) (b : RegistryWard G q bar)
    (T : ThinAction F q bar) (U : ThinShell F.density) (R : CurrentEntries G T)

def ThinAction.stress : SpinStress W := stressFromCurrent (fun i => descentPhase • q i)
  (fun i => descentPhase • bar i) (actualCommonClassDeriv q bar) T.current

def ThinAction.tensor (j k : HookIdx) : Bool × W := (false,upperStress T.stress j k)

theorem ThinAction.blocks : ActualCommonFullStressBlocks (fun i => descentPhase • q i)
    (fun i => descentPhase • bar i) (actualCommonClassDeriv q bar) T.current T.stress (κ := 2) :=
  stressFromCurrent.blocks _ _ _ _

local notation "K" => b.labels
local notation "FA" => measuredAnchors L b T U R
local notation "LC" => ActualFreeLabelClosure.fromTagged G.sector.fields b.parity L.smear (fun _ _ _ => rfl)
local notation "π₀" => actualCommonParityProject (G.a G.z)
local notation "hs" => actualCommonParityProject_sum (G.a G.z)
local notation "hp" => (fun f p t w => central_project L b.parity p t w f)
local notation "e₀" => actualTaggedCommonEquiv G.sector K FA L.smear (fun _ _ _ => rfl)
  b.parity π₀ hs hp L.injective

include L b U R in
theorem registered_conservation : conservedStress G.sector T.tensor := by
  have hRead := actualTaggedCommonEquiv_smear G.sector K FA L.smear (fun _ _ _ => rfl)
    b.parity π₀ hs hp L.injective
  have hEq := actualCommonFullStress_identify G.sector K FA (e₀)
    (fun i => descentPhase • q i) (fun i => descentPhase • bar i)
    (actualCommonClassDeriv q bar) T.current
    (actualTaggedCommonEquiv_Q G.sector K FA L.smear (fun _ _ _ => rfl)
      b.parity π₀ hs hp L.injective q (fun _ _ _ => rfl))
    (actualTaggedCommonEquiv_bar G.sector K FA L.smear (fun _ _ _ => rfl)
      b.parity π₀ hs hp L.injective bar (fun _ _ _ => rfl))
    (actualTaggedCommonEquiv_deriv G.sector K FA L.smear (fun _ _ _ => rfl)
      b.parity π₀ hs hp L.injective q bar (fun _ _ _ => rfl) (fun _ _ _ => rfl))
    (actualTaggedCommonEquiv_J G.sector K FA L.smear (fun _ _ _ => rfl)
      b.parity π₀ hs hp L.injective T.current (measuredAnchors.current L b T U R)
      (fun i j => actualCommonParityProject_even _ (R.fixed i j)))
    T.stress (by norm_num : (2:ℝ) ≠ 0) T.blocks
  exact stress_from_compact_matches G.sector T.tensor (actualFaithfulChart G.sector K FA (LC)) _
    (actualFZStress_nativeConservation G.sector K FA 2)
    (actualFZStress_originalMatch G.sector K FA (LC) (e₀) hRead T.stress hEq)

include L b U R in
theorem registered_stress_ward (test : wordStress G.sector T.tensor (registryWord G)) :
    ActualOriginalStressWard (Z := G.sector) (fun j => T.tensor j 0) :=
  full_stress_ward G.sector T.tensor (fun i j => b.parity (T.tensor i j))
    (registered_conservation L b T U R) (registryWord G) (registry_total G) test

#print axioms XuGap.NativeSchwartz.ThinAction.stress
#print axioms XuGap.NativeSchwartz.ThinAction.tensor
#print axioms XuGap.NativeSchwartz.ThinAction.blocks
#print axioms XuGap.NativeSchwartz.registered_conservation
#print axioms XuGap.NativeSchwartz.registered_stress_ward
end XuGap.NativeSchwartz
