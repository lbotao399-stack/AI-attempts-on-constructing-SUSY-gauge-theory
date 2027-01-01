import SeaRoster.Envelope

/-! The same bill pays for a masked term for any choice of the entire synthesis table. -/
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
def ceilingAt (t : ℝ) (p : Profile U (2*d)) := density r t U * capAt I F t p

theorem inflate {A B C : ℝ} {v : ℝ → ℂ} (h : PathBound t A C v) (k : A ≤ B) :
    PathBound t B C v :=
  ⟨h.nn.trans k,h.cost,fun m e => (h.size m e).trans k,fun l q s u z =>
    (h.walk l q s u z).trans (mul_le_mul_of_nonneg_left k h.cost)⟩

include ht hu in
theorem ceiling_nn (p : Profile U (2*d)) : 0 ≤ ceilingAt r U I F t p :=
  mul_nonneg (density_nn r U ht hu) (majorant_nn (fun _ _ => shell_nn I F t) _ _ _)

include ht hu in
theorem projected_path (f : Fin (2*d) → Row r.geometry.n) (p : Profile U (2*d))
    (h : ∀ i, FromFrame I F (f i)) :
    PathBound t (ceilingAt r U I F t p) (1 + 3*d) (atomAt r U f p) := by
  refine inflate (native_path r U ht hu f p) ?_
  by_cases a : gaugeDensity r.beta U = 0
  · simp [bill,ceilingAt,density,a]
  exact mul_le_mul_of_nonneg_left (cap_at a I F t f h p) (density_nn r U ht hu)

include ht hu in
theorem masked_path (f : Fin (2*d) → Row r.geometry.n) (p : Profile U (2*d))
    (h : ∀ i, FromFrame I F (f i)) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    PathBound t (ceilingAt r U I F t p) (1 + 3*d) (fun m => z * atomAt r U f p m) := by
  have v := prod_path (multiplier _ hz t) (projected_path r U I F ht hu f p h)
  rwa [one_mul,zero_add] at v

#print axioms XuGap.SeaRoster.ceilingAt
#print axioms XuGap.SeaRoster.inflate
#print axioms XuGap.SeaRoster.ceiling_nn
#print axioms XuGap.SeaRoster.projected_path
#print axioms XuGap.SeaRoster.masked_path

end XuGap.SeaRoster
