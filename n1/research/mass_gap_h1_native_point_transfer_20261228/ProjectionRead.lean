import D4Bridge.NativeProjection
import D4Bridge.SignedTests

/-! Apply the real hook transpose after testing, so that no real scalar structure
on the abstract multiplet needs to be supplied. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

theorem projection_eval {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (X : Transpose.Array3 (Hook.Read Y)) (i j k : Fin 4) (f : Hook.S) :
    Transpose.proj X i j k f = Transpose.proj (fun a b d => X a b d f) i j k := by
  simp only [Transpose.proj_at,Transpose.left,Transpose.alt,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply]

def rawDensity (U : SpinStress V) (κ : ℝ) :
    Transpose.Array3 (Hook.Read (Module.End ℂ J.resolution.smooth)) :=
  fun i j k => (chartDensity C (D1.cart3 (D1.raw F true κ U) i j k)).comp toChartTest

theorem projection_read (U : SpinStress V) (κ : ℝ) (i j k : Fin 4) (f : HookFn)
    (hf : HasCompactSupport f.val) :
    chartDensity C (cartesian (F.tensor U κ Complex.I) i j k) f =
      Transpose.proj (rawDensity C U κ) i j k (toHookTest f) := by
  rw [← chart_apply C _ f hf,projection_eval,PointMultiplet.tensor,same_project,same_raw]
  let X := D1.raw F true κ U
  let L := chartMap C f hf
  change L (D1.cart3 (D1.project X) i j k) = _
  rw [Cartesian.map_project,Cartesian.project_cart]
  suffices h : D1.cart3 (fun a b d => L (X a b d)) =
      fun a b d => rawDensity C U κ a b d (toHookTest f) by rw [h]
  funext a b d
  rw [← Cartesian.map_three]
  exact chart_apply C _ f hf

theorem projection_pair (U : SpinStress V) (κ : ℝ) (f : Transpose.Array3 HookFn)
    (h : IsHook f) (hf : ∀ i j k, HasCompactSupport (f i j k).val) :
    (∑ i, ∑ j, ∑ k, tensorWeight i j k •
      chartDensity C (cartesian (F.tensor U κ Complex.I) i j k) (f i j k)) =
    ∑ i, ∑ j, ∑ k, tensorWeight i j k •
      chartDensity C (D1.cart3 (D1.raw F true κ U) i j k) (f i j k) := by
  have a := (Transpose.transpose (rawDensity C U κ) (signedTests f)).symm
  rw [signed_project h] at a
  simp only [Transpose.dot,signedTests,map_smul] at a
  simp_rw [fun i j k => projection_read C U κ i j k _ (hf i j k)]
  exact a

#print axioms XuGap.NativeSchwartz.projection_eval
#print axioms XuGap.NativeSchwartz.rawDensity
#print axioms XuGap.NativeSchwartz.projection_read
#print axioms XuGap.NativeSchwartz.projection_pair
end XuGap.NativeSchwartz
