import SeaMoment.Extremal
import SeaMoment.Original

/-! A single signed test simultaneously maximizes the common-divisor difference for each height window. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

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
open SeaEndpoint
variable (r : FixedRegulator) (p : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
variable {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)

theorem gate_identity (a b : Fin 3) (E : Set ℝ) :
    (fun z => bestGate a b E z * SeaFilter.polarity a b z) =
    (Set.univ ×ˢ E : Set (SU2 × ℝ)).indicator (fun _ => (1:ℂ)) := by
  funext z
  by_cases h : z.2 ∈ E
  · simp only [bestGate,SeaFilter.select,Set.indicator_of_mem h,mul_one,
      Set.indicator_of_mem (show z ∈ (Set.univ ×ˢ E : Set (SU2 × ℝ)) from ⟨Set.mem_univ _,h⟩),
      SeaFilter.polarity,side]
    split <;> simp
  simp [bestGate,SeaFilter.select,h]

def liftCost (φ : Test) :=
  ‖((SeaZero.volume r t / SeaZero.volume r 0:ℝ):ℂ) *
    raw (tuned r t ht hu) p i l a b (φ ∘ jointReport (s:=bare r) (.edge p i)) -
    raw (bare r) p i l a b (φ ∘ jointReport (s:=bare r) (.edge p i))‖

def gapOf (r : FixedRegulator) (t : ℝ) (E : Set ℝ) :=
  ((SeaZero.volume r t / SeaZero.volume r 0) * (readings r t).real E -
    (endpoint r).real E) / 2

include ht hu

theorem lift_identity {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    liftCost r p i l a b ht hu φ =
    ‖((SeaZero.volume r t / SeaZero.volume r 0:ℝ):ℂ) *
      (∫ z, φ z * SeaFilter.polarity a b z ∂productLaw (tuned r t ht hu) a b) -
      (∫ z, φ z * SeaFilter.polarity a b z ∂edgeLaw r a b)‖ := by
  have h := (joint (tuned_rho r t ht hu) p i l a b).2.2.2 φ hφ bφ
  change -(coefficient (s:=bare r) p i l * raw (tuned r t ht hu) p i l a b
    (φ ∘ jointReport (s:=bare r) (.edge p i))) = _ at h
  rw [← h,← edge_formula r p i l a b hφ bφ,mul_neg,mul_left_comm,neg_sub_neg,← mul_sub,
    norm_mul,coefficient_unit,one_mul,norm_sub_rev]
  rfl

theorem gap_nonneg {E : Set ℝ} (he : MeasurableSet E) :
    0 ≤ gapOf r t E := by
  have w := (unnormalized r le_rfl ht.le hu he).1
  rw [at_zero] at w
  unfold gapOf
  apply div_nonneg _ (by norm_num)
  rw [sub_nonneg,div_mul_eq_mul_div,le_div_iff₀ (volume_pos r),mul_comm _ (SeaZero.volume r 0)]
  exact sub_nonneg.mp w

#print axioms XuGap.SeaMoment.gate_identity
#print axioms XuGap.SeaMoment.liftCost
#print axioms XuGap.SeaMoment.gapOf
#print axioms XuGap.SeaMoment.lift_identity
#print axioms XuGap.SeaMoment.gap_nonneg

end XuGap.SeaMoment
