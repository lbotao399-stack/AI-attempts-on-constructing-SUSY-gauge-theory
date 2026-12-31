import SeaSquare.Observation

/-! Separate upper bounds remain valid for the supremum over jointly selected mass meshes. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)
variable (G : Selection r U I F (d+2))

def drawPrice (b : ℝ) (q : Profile U (2*(d+2)) → Walk t)
    (p : Profile U (2*(d+2))) :=
  max ‖pick r U I F G p ((q p).atMass 0)‖
    (bothLengths r (pick r U I F G p) (q p).size (q p).atMass / (2+surcharge d t b))

def panel (b : ℝ) (q : Profile U (2*(d+2)) → Walk t) :=
  ∑ p ∈ band r U b (d+2) d, drawPrice r U I F G b q p

include ht hu hb in
theorem panel_bound (q : Profile U (2*(d+2)) → Walk t) :
    panel r U I F G b q ≤ centerTab r U I F t b (d+2) d := by
  rw [centerTab,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have h := chosen r U I F ht hu hb G p hp
  apply max_le
  · exact h.size _ ⟨(q p).start,((q p).sorted (Nat.zero_le _)).trans (q p).stop⟩
  have pos : 0 < 2+surcharge d t b := add_pos_of_pos_of_nonneg (by norm_num)
    (surcharge_nn d ht.le hb)
  rw [div_le_iff₀ pos]
  apply (SeaFour.both r h ht hu _ _ (q p).sorted (q p).start (q p).stop).trans_eq
  unfold allowanceAt
  ring

def meshCap (d : ℕ) (t b : ℝ) : ENNReal :=
  ⨆ P : Selection r U I F (d+2), ⨆ q : Profile U (2*(d+2)) → Walk t,
    ENNReal.ofReal (panel r U I F P b q)

include ht hu hb in
theorem mesh_bound (s : ℕ) : meshCap r U I F s t b ≤
    ENNReal.ofReal (centerTab r U I F t b (s+2) s) :=
  iSup_le fun P => iSup_le fun q =>
    ENNReal.ofReal_le_ofReal (panel_bound r U I F ht hu hb P q)

#print axioms XuGap.SeaSquare.drawPrice
#print axioms XuGap.SeaSquare.panel
#print axioms XuGap.SeaSquare.panel_bound
#print axioms XuGap.SeaSquare.meshCap
#print axioms XuGap.SeaSquare.mesh_bound

end XuGap.SeaSquare
