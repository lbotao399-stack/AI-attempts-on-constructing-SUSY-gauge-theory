import SeaRoster.CenteredHigh
import SeaRoster.Magnitudes
import SeaRoster.Scaling
import SeaRoster.Assembly
import SeaRoster.Action

/-! All matching terms in absolute value at positive mass, including masks which can split equal-colour cancellations. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)
def centerCap (t : ℝ) (p : Profile U (2*d)) :=
  majorant (fun (_ _ : Unit) => onlyCenter I F t) d (fun _ => ()) p

def centerTab (t b : ℝ) (j s : ℕ) :=
  density r t U * ∑ p ∈ band r U b j s, centerCap r U I F t p

include ht hu in
theorem centerTab_nn (b : ℝ) (j s : ℕ) :
    0 ≤ centerTab r U I F t b j s :=
  mul_nonneg (density_nn r U ht hu) (Finset.sum_nonneg fun p _ =>
    majorant_nn (fun _ _ => onlyCenter_nn I F t) j (fun _ : Fin (2*j) => ()) p)

include ht hu hb cap in
theorem center_bound_all (j s : ℕ) :
    centerTab r U I F t b j s ≤
      density r t U * allowance (action r I F U t) (D/b) j s := by
  by_cases a : gaugeDensity r.beta U = 0
  · simp [centerTab,density,a]
  have h := binomial (high (U:=U) b) (fun (_ _ : Unit) => onlyCenter I F t)
    (fun _ => True) (action_nn r U I F t)
    (div_nonneg ((massSq_nn r I F).trans cap) hb.le) (fun _ _ => onlyCenter_nn I F t)
    (fun _ _ _ _ => le_of_eq (centered_sum r U I F t))
    (fun _ _ _ _ => centered_high r U I F ht hu hb cap a)
    j (fun _ => ()) (fun _ => trivial) s
  rw [centerTab,band,Finset.sum_filter]
  exact mul_le_mul_of_nonneg_left h (density_nn r U ht hu)

def factorK (s : ℕ) (D b : ℝ) := indexCost s * (D/b)^s * D

theorem factorK_nn (s : ℕ) (hD : 0 ≤ D) (h : 0 < b) : 0 ≤ factorK s D b :=
  mul_nonneg (mul_nonneg (indexCost_nn _) (pow_nonneg (div_nonneg hD h.le) _)) hD

include ht hu hb cap in
theorem center_bound_two (s : ℕ) :
    centerTab r U I F t b (s+2) s ≤ factorK s D b * SeaIsotropy.aggregate r I F t U := by
  apply le_trans (center_bound_all r U I F ht hu hb cap (s+2) s)
  rw [allowance,Nat.add_sub_cancel_left,factorK,indexCost]
  have v := mul_le_mul_of_nonneg_left (centered_square r U I F ht hu cap)
    (mul_nonneg (indexCost_nn s) (pow_nonneg (div_nonneg ((massSq_nn r I F).trans cap) hb.le) s))
  unfold indexCost at v
  linarith only [v]

#print axioms XuGap.SeaRoster.centerCap
#print axioms XuGap.SeaRoster.centerTab
#print axioms XuGap.SeaRoster.centerTab_nn
#print axioms XuGap.SeaRoster.center_bound_all
#print axioms XuGap.SeaRoster.factorK
#print axioms XuGap.SeaRoster.factorK_nn
#print axioms XuGap.SeaRoster.center_bound_two

end XuGap.SeaRoster
