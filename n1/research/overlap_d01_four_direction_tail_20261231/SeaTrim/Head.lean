import SeaTrim.Degree

/-! The split is made on the original frame, before the physical root and before summing over histories. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaSquare
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
variable {ι : Type*} (I : Finset ι) (F : ι → Row n)
variable (H R : ι → Row n)

def warp (z : ℂ) (i : ι) := z • H i + R i

omit [NeZero n] in
theorem warp_one (h : ∀ i, F i = H i + R i) : warp H R 1 = F := by
  funext i
  simp [warp,h i]

omit [NeZero n] in
theorem synth_warp (v : ι → ℂ) (z : ℂ) :
    synthesis I (warp H R z) v = z • synthesis I H v + synthesis I R v := by
  simp only [synthesis,warp,smul_add,Finset.sum_add_distrib,Finset.smul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => smul_comm _ _ _)

def holds (U : Config n) (S : Submodule ℂ (Row n)) :=
  ∀ i ∈ I, ∀ c : Colour U, painted (H i) c ∈ S

theorem in_head {S : Submodule ℂ (Row n)} (h : holds I H U S)
    (v : ι → ℂ) (c : Colour U) : painted (synthesis I H v) c ∈ S := by
  change (heightProjection U c).vecMulLinear (∑ i ∈ I, v i • H i) ∈ S
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  exact S.smul_mem _ (h i hi c)

include a in
theorem synth_reverse {S : Submodule ℂ (Row n)} (h : holds I H U S)
    (w : Module.finrank ℂ S ≤ k)
    (v : Fin (2*d) → ι → ℂ) (p : Profile U (2*d)) (m : ℝ) :
    ReverseAt k (fun z => packet (fun j => synthesis I (warp H R z) (v j)) p m) := by
  simp_rw [synth_warp]
  exact reverse_packet (h:=fun j => synthesis I H (v j)) (p:=p)
    a S (fun i => in_head I H h _ _) w _ m

#print axioms XuGap.SeaTrim.warp
#print axioms XuGap.SeaTrim.warp_one
#print axioms XuGap.SeaTrim.synth_warp
#print axioms XuGap.SeaTrim.holds
#print axioms XuGap.SeaTrim.in_head
#print axioms XuGap.SeaTrim.synth_reverse

end XuGap.SeaTrim
