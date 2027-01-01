import SeaMeasured.Walk
import SeaMeasured.Vanish
import SeaMeasured.Mesh

/-! Actual finite path data. Only the signed estimate for distant endpoints at a common root is requested. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : ι → Ω → Row r.geometry.n) (z : ι → ℝ)
variable {f h : Ω → Row r.geometry.n} {t y : ℝ}
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {κ : Type*} (o : ι → κ) (near : ι → ι → Prop)
variable {A B J M N : ℝ}
variable {τ K w C P : ℝ}
variable (i : Fin 4) (e : ι → Route r.geometry.n)
def pathsOn := fun j => endpoint i (e j) ∘ U

def Distant (t B : ℝ) : Prop :=
  ∀ j ∈ I, ∀ k ∈ I, (e j).root = (e k).root → ¬near j k →
    (∫ w, word r U t (signSpin i) (pathsOn r U i e j) (pathsOn r U i e k) w ∂μ) ≤ B

include law in
theorem native (ht : 0 < t) (hu : t ≤ 1) (b : Distant r μ U I near i e t B) :
    Tests r μ U I (pathsOn r U i e) (fun j => (e j).root) near t 3 B := by
  refine from_words r μ U I _ _ _ ht hu (σ:=signSpin i) (fun j _ =>
    ae_of_all μ fun w => endpoint_weyl i (e j) (U w)) ?_ ?_ ?_ b
  · exact fun j _ k _ => (on_history r μ U law ht hu (endpoint_weyl i (e j))
      (endpoint_weyl i (e k)) (endpoint_cont i (e j)) (endpoint_cont i (e k))).1
  · exact fun j _ => ⟨colours (e j).tip i,three_slots _ _,ae_of_all μ fun w =>
      endpoint_block i (e j) (U w)⟩
  · exact fun j _ k _ h => distinct r μ U law ht hu h (endpoint_root i (e j))
      (endpoint_root i (e k)) (endpoint_weyl i (e j)) (endpoint_weyl i (e k))
      (endpoint_cont i (e j)) (endpoint_cont i (e k))

#print axioms XuGap.SeaMeasured.pathsOn
#print axioms XuGap.SeaMeasured.Distant
#print axioms XuGap.SeaMeasured.native

end XuGap.SeaMeasured
