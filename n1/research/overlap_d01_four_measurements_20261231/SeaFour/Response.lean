import SeaFour.Difference
import SeaFour.Applied
import SeaFour.Normalize

/-! An adaptive row replacement in any slot with one physical partition function. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaMeasured
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι κ : Type*} (I : Finset ι) (J : Finset κ)
variable (F : Ω → ι → Row r.geometry.n) (H : Ω → κ → Row r.geometry.n)
variable {t D R P Q M a : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable (f f' g h k : Ω → Row r.geometry.n) (s : Fin 4)
variable (v : Ω → ι → ℂ) (x y : Ω → κ → ℂ)
variable (b : ∀ z, ∑ i ∈ I, ‖v z i‖^2 ≤ 1)
variable (d : ∀ z, ∑ i ∈ J, ‖x z i‖^2 ≤ 1) (e : ∀ z, ∑ i ∈ J, ‖y z i‖^2 ≤ 1)
variable (right : ∀ z, ‖col (k z)‖^2 ≤ D)
variable (df : ∀ z, f z-f' z = synthesis I (F z) (v z))
variable (gg : ∀ z, g z = synthesis J (H z) (x z)) (hh : ∀ z, h z = synthesis J (H z) (y z))
def subtraction (z : Ω) (m : ℝ) :=
  positioned r (U z) (f z) (g z) (h z) (k z) s m -
    positioned r (U z) (f' z) (g z) (h z) (k z) s m

include ht hu b d e right df gg hh in
theorem read_difference (a : PaidFour r μ U I J F H t D P)
    (meas : ∀ m ∈ Set.Icc 0 t, AEStronglyMeasurable
      (fun z => subtraction r U f f' g h k s z m) μ) :
    PathBound t (3*P) 8 (observed r μ (subtraction r U f f' g h k s)) := by
  obtain ⟨A,i,p,_,z⟩ := a
  apply normalized r ht hu μ A _ _ i meas p
  intro w
  exact free_slot r (U w) (f w) (g w) (h w) (k w) (f' w) I J (F w) (H w) (z w)
    (v w) (x w) (y w) (b w) (d w) (e w) (right w) (df w) (gg w) (hh w) s

theorem signed_integral {A t : ℝ} {v : ℝ → ℂ}
    (h : PathBound t (3*A) 8 v) (q : Walk t) :
    ‖v (q.atMass 0)‖ ≤ 3*A ∧ SeaChiral.length v q.size q.atMass ≤ 24*A :=
  ⟨h.size _ ⟨q.start,(q.sorted (Nat.zero_le _)).trans q.stop⟩,
    (h.walk q.size q.atMass q.sorted q.start q.stop).trans_eq (by ring)⟩

#print axioms XuGap.SeaFour.subtraction
#print axioms XuGap.SeaFour.read_difference
#print axioms XuGap.SeaFour.signed_integral

end XuGap.SeaFour
