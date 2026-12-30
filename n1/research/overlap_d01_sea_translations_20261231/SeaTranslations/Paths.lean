import SeaTranslations.SpinEquality

/-! Prescribed roots in the earlier dressed endpoint experiment. These bounds scale with the mass. -/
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
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

open SeaEndpoint
include hs

theorem common_price (j k : Slot s.reference.geometry.n) :
    budget s (readRow s j) = budget s (readRow s k) := by
  rcases j with ⟨x,i,a⟩
  rcases k with ⟨y,l,b⟩
  rw [price_at_site hs x y,price_spin hs y i a,price_spin hs y l b,
    colour_at_site hs y 0 a,colour_at_site hs y 0 b]

theorem paths (j : Slot s.reference.geometry.n) {y : Site s.reference.geometry.n}
    (p : Walk j.1 y) (b : Fin 3) (e : j.1 ≠ y) :
    let f := readRow s j
    let g := pairedFamily s (incoming p j.2.1 b)
    let floor := s.mass * gain s.reference.geometry.n
    0 < floor ∧
    best s f g (MeasurableSpace.comap Prod.snd inferInstance) = 0 ∧
    floor / 3 ≤ ‖value s f g (SeaEndpoint.probe p j.2.2 b)‖ ∧
    floor / 2 ≤ best s f g (reports p) ∧
    IsGreatest (positive_scores s f g (reports p)) (budget s f / 4) := by
  dsimp only
  have h := fixed_price hs j
  have t := price_half hs p j.2.2 b j.2.1 e le_rfl (tag_joint p j.2.2 b)
  rw [probe_price hs p j.2.2 b j.2.1 e,t.1]
  exact ⟨stage_floor hs,alone hs p j.2.2 b j.2.1 e,
    div_le_div_of_nonneg_right h (by norm_num),div_le_div_of_nonneg_right h (by norm_num),t.2⟩

#print axioms XuGap.SeaTranslations.common_price
#print axioms XuGap.SeaTranslations.paths

end XuGap.SeaTranslations
