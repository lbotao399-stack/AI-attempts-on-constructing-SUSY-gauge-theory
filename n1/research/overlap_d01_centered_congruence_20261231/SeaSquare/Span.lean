import SeaSquare.Basis

/-! Count visible dimensions in the span of the original frame after resolving each low height. -/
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
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
variable {ι : Type*} (I : Finset ι) (F : ι → Row n)
def below (U : Config n) (b : ℝ) : Submodule ℂ (Row n) :=
  Submodule.span ℂ {v | ∃ c : Colour U, c.val < b ∧ ∃ i ∈ I, v = painted (F i) c}

def widthLow (U : Config n) (b : ℝ) := Module.finrank ℂ (below I F U b)

theorem inside {b : ℝ} {c : Colour U} (h : c.val < b)
    {f : Row n} (u : FromFrame I F f) :
    painted f c ∈ below I F U b := by
  obtain ⟨v,_,rfl⟩ := u
  change (heightProjection U c.val).vecMulLinear (∑ i ∈ I, v i • F i) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (show painted (F i) c ∈ {w | ∃ q : Colour U, q.val < b ∧ ∃ l ∈ I, w = painted (F l) q}
      from ⟨c,h,i,hi,rfl⟩))

theorem low_width (b : ℝ) {f : Fin k → Row n} {p : Profile U k}
    (g : ∀ i, FromFrame I F (f i)) (v : LinearIndependent ℂ (coloured f p)) :
    (low p b).card ≤ widthLow I F U b := by
  let l : ↥(low p b) → below I F U b := fun i =>
    ⟨coloured f p i,inside I F (c:=p i) (Finset.mem_filter.mp i.property).2 (g i)⟩
  have z : LinearIndependent ℂ l :=
    LinearIndependent.of_comp (below I F U b).subtype
      (v.comp (fun i : ↥(low p b) => (i.val : Fin k)) Subtype.val_injective)
  simpa only [Fintype.card_coe,widthLow] using z.fintype_card_le_finrank

include a in
theorem six_free {f : Fin (2*(d+2)) → Row n} {p : Profile U (2*(d+2))}
    (b : ℝ) (g : ∀ i, FromFrame I F (f i))
    (miss : ¬ 2*d ≤ SeaRoster.count (high b) p + 1) (nz : packet f p x ≠ 0) :
    6 ≤ widthLow I F U b := by
  have h := low_width I F b g (packet_free a nz)
  have z := low_count p b
  omega

#print axioms XuGap.SeaSquare.below
#print axioms XuGap.SeaSquare.widthLow
#print axioms XuGap.SeaSquare.inside
#print axioms XuGap.SeaSquare.low_width
#print axioms XuGap.SeaSquare.six_free

end XuGap.SeaSquare
