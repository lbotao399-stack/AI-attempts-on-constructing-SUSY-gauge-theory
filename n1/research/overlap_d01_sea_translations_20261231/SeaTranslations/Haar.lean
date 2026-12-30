import SeaTranslations.MirrorLinks

/-! Change variables in the original product measure without any density or normalization ratio. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ} [NeZero n]
open ActualMicroscopicRowsU01 ActualU1GaugeAdmissionU01

omit [NeZero n] in
theorem flip_integral (p : Link n → Prop) [DecidablePred p] (f : Config n → ℂ) :
    (∫ U, f (fun e => if p e then (U e)⁻¹ else U e) ∂linkMeasure n) =
      ∫ U, f U ∂linkMeasure n := by
  let h : Link n → SU2 → SU2 := fun e u => if p e then u⁻¹ else u
  have m : MeasurePreserving (fun U e => h e (U e)) (linkMeasure n) (linkMeasure n) := by
    apply measurePreserving_pi (fun _ => gaugeHaar) (fun _ => gaugeHaar) (f:=h)
    intro e
    by_cases q : p e
    · simpa only [h,q,if_true] using inversion_haar
    simpa only [h,q,if_false] using MeasurePreserving.id gaugeHaar
  have undo (U : Config n) : (fun e => h e (h e (U e))) = U := by
    funext e
    by_cases q : p e <;> simp [h,q]
  let H : Config n ≃ᵐ Config n :=
    ⟨⟨fun U e => h e (U e),fun U e => h e (U e),undo,undo⟩,m.measurable,m.measurable⟩
  exact m.integral_comp H.measurableEmbedding f

theorem mirror_integral (μ : Fin 4) (f : Config n → ℂ) :
    (∫ U, f (mirrored μ U) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n := by
  let k := (mirrorLink_twice (n:=n) μ).toPerm
  let j : Config n → Config n := fun U e => if e.2 = μ then (U e)⁻¹ else U e
  exact (relabel_integral k (fun U => f (j U))).trans (flip_integral (fun e => e.2 = μ) f)

#print axioms XuGap.SeaTranslations.flip_integral
#print axioms XuGap.SeaTranslations.mirror_integral

end XuGap.SeaTranslations
