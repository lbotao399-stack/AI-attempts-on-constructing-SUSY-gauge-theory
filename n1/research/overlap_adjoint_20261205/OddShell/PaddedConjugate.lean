import OddShell.PaddedFamily
import XuGap.OriginalE4OddShellTerminal851

/-! Both original tests use the physical conjugation, including the double conjugate on the second test. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)

theorem padded_physical_pair {x : V} (hx : ∀ f, F.smear f false x = 0)
    (h : nativeE4CurlDecay C x) : OriginalE4OddShellBound851 C x := by
  let i := C.label true x
  have label : C.full x = originOp (Z.fields.form i) := nativeE4OddLabel C hx
  unfold nativeE4CurlDecay at h
  rw [label] at h
  have hc : Tendsto (fun E : ℝ =>
      ‖physicalPoint (Z.fields.form (Z.fields.conjugate i)) E 0‖ / E^((9:ℝ)/2))
      (𝓝[>] 0) (𝓝 0) := by
    refine h.congr' (Eventually.of_forall fun E => ?_)
    dsimp only
    rw [originalE4PhysicalConjugate851 (Z := Z) i E 0,ContinuousLinearMap.adjoint.norm_map]
    rfl
  intro e hp _ he U hu f η _ hη hf r
  have a := (actualDiamond_support η hη f hf).1
  have b : HasCompactSupport (⇑(actualConjugateSpaceTest f) : Momentum → ℂ) := by
    rw [HasCompactSupport,actualConjugateSpaceTest_tsupport]
    exact a
  refine ⟨padded_read_family Z _ hc e hp he U hu f a r,?_⟩
  rw [Z.fields.involutive]
  exact padded_read_family Z i (a := (9:ℝ)/2) h e hp he U hu _ b r

#print axioms XuGap.NativeSchwartz.padded_physical_pair
end XuGap.NativeSchwartz
