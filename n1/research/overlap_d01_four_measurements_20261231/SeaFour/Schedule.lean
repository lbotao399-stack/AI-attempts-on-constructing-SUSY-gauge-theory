import SeaFour.Joint

/-! Select a start value or either total variation in each cell. -/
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
def takeCost (r : FixedRegulator) (v : ℝ → ℂ) (q : Walk t) :=
  max ‖v (q.atMass 0)‖ (bothLengths r v q.size q.atMass / 8)

def sampled (c d : ℝ) := takeCost r (entry r U I J F H p c d) (p.walk c d)

def total :=
  ∑ c ∈ spectrumRows U, ∑ d ∈ spectrumRows U, sampled r U I J F H p c d

include ht hu in
theorem sampled_bound {c d : ℝ} (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U) :
    sampled r U I J F H p c d ≤ density r t U * account F H p c d := by
  have v := entry_path r U I J F H ht hu p hc hd
  let q := p.walk c d
  apply max_le
  · exact v.size _ ⟨q.start,(q.sorted (Nat.zero_le _)).trans q.stop⟩
  have w := both r v ht hu q.size q.atMass q.sorted q.start q.stop
  rw [div_le_iff₀ (show 0 < (8:ℝ) by norm_num)]
  change bothLengths _ _ q.size q.atMass ≤ _
  linarith only [w]

include ht hu hD hR in
theorem total_bound :
    total r U I J F H p ≤ common r U I J F H t D R :=
  (Finset.sum_le_sum (fun _ hc => Finset.sum_le_sum
    (fun _ hd => sampled_bound r U I J F H ht hu p hc hd))).trans
      (joint_cost r U I J F H ht hu hD hR p)

def maximum (t D : ℝ) : ENNReal :=
  ⨆ v : Panel U I J t D, ENNReal.ofReal (total r U I J F H v)

include ht hu hD hR in
theorem maximum_bound :
    maximum r U I J F H t D ≤ ENNReal.ofReal (common r U I J F H t D R) :=
  iSup_le fun v => ENNReal.ofReal_le_ofReal (total_bound r U I J F H ht hu hD hR v)

#print axioms XuGap.SeaFour.takeCost
#print axioms XuGap.SeaFour.sampled
#print axioms XuGap.SeaFour.total
#print axioms XuGap.SeaFour.sampled_bound
#print axioms XuGap.SeaFour.total_bound
#print axioms XuGap.SeaFour.maximum
#print axioms XuGap.SeaFour.maximum_bound

end XuGap.SeaFour
