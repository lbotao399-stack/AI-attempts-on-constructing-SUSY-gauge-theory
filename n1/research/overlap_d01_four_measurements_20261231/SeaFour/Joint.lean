import SeaFour.Panel

/-! A joint second moment leaves exactly one density and two separate powers. -/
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
variable (r : FixedRegulator) (U : r.gaugeConfig) {ι κ : Type*} (I : Finset ι) (J : Finset κ)
variable (F : ι → Row r.geometry.n) (H : κ → Row r.geometry.n)
variable {t D R : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hD : 0 ≤ D) (hR : 0 < R)
variable (p : Panel U I J t D)
def invoice : ℝ :=
  ∑ c ∈ spectrumRows U, ∑ d ∈ spectrumRows U, density r t U * account F H p c d

def common (t D R : ℝ) :=
  D * ((1/R) * power r U I F t + R * power r U J H t)

include ht hu hD hR in
theorem joint_cost :
    invoice r U I J F H p ≤ common r U I J F H t D R := by
  unfold invoice
  simp only [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc =>
    Finset.sum_le_sum fun d hd => account_bound F H p hc hd) (density_nn r U ht hu))
  have e := rectangle (spectrumRows U) (spectrumRows U) (fan I F U t)
    (fan J H U t) (rightSize U p.K p.L)
  have l := e.trans (mul_le_mul_of_nonneg_left p.joint (mul_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  exact rectangle_price (density_nn r U ht hu)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hD (fan_power r U ht hu I F) (fan_power r U ht hu J H) hR l

def entry (c d : ℝ) :=
  dressed r U (synthesis I F (p.left c d)) (p.K c d) (synthesis J H (p.second c d)) (p.L c d)
    (p.firstMark c d) (p.secondMark c d) c d

include ht hu in
theorem entry_path {c d : ℝ} (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U) :
    PathBound t (density r t U * account F H p c d) 7 (entry r U I J F H p c d) :=
  dressed_path r U hc hd ht hu _ _ _ _ _ _

#print axioms XuGap.SeaFour.invoice
#print axioms XuGap.SeaFour.common
#print axioms XuGap.SeaFour.joint_cost
#print axioms XuGap.SeaFour.entry
#print axioms XuGap.SeaFour.entry_path

end XuGap.SeaFour
