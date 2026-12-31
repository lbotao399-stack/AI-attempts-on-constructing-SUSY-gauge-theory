import SeaTrim.Polarize

/-! Any nonzero subterm uses at most the dimension of its selected projected rows. -/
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

variable {h u : Fin (2*d) → Row n} {p : Profile U (2*d)}
variable (S : Submodule ℂ (Row n)) (wh : ∀ i, painted (h i) (p i) ∈ S)

include a wh in
theorem heads_le (l : Fin (2*d) → Bool) (q : packet (blend h u l) p x ≠ 0) :
    (heads l).card ≤ Module.finrank ℂ S := by
  have sub (i : ↥(heads l)) : coloured (blend h u l) p i ∈ S := by
    simpa only [SeaSquare.coloured,blend,(Finset.mem_filter.mp i.property).2,ite_true] using wh i
  let g : ↥(heads l) → S := fun i => ⟨_,sub i⟩
  have w : LinearIndependent ℂ g :=
    LinearIndependent.of_comp S.subtype
      ((packet_free a q).comp (fun i : ↥(heads l) => (i.val : Fin (2*d))) Subtype.val_injective)
  simpa only [Fintype.card_coe] using w.fintype_card_le_finrank

include a wh in
theorem reverse_packet (w : Module.finrank ℂ S ≤ k) (u : Fin (2*d) → Row n) (m : ℝ) :
    ReverseAt k (fun z => packet (fun i => z • h i + u i) p m) := by
  simp_rw [packet_split]
  apply reverse_sum
    (u:=fun l z => z ^ (heads l).card * packet (blend h u l) p m)
  intro l _
  by_cases q : packet (blend h u l) p m = 0
  · simpa [q] using (reverse_zero (k:=k))
  exact reverse_mono ((heads_le a S wh l q).trans w) _

#print axioms XuGap.SeaTrim.heads_le
#print axioms XuGap.SeaTrim.reverse_packet

end XuGap.SeaTrim
