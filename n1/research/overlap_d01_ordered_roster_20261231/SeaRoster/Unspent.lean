import SeaRoster.Colour

/-! Exactly one fourth-root factor for each unused complex eigendirection. -/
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
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
def free (p : Profile U k) : Finset (Slot n) :=
  Finset.univ \ (if h : Fits p then Finset.univ.image h.choose else ∅)

def spare (p : Profile U k) (m : ℝ) :=
  Real.sqrt (Real.sqrt (∏ j ∈ free p, level (energyEigen U j) m))

def root (c x : ℝ) := Real.sqrt (SeaFour.radius c x)

def toll (p : Profile U k) (m : ℝ) := ∏ i, root (p i) m

theorem spare_nn (p : Profile U k) (m : ℝ) : 0 ≤ spare p m := Real.sqrt_nonneg _

theorem spare_cont (p : Profile U k) : Continuous (spare p) := by
  unfold spare level
  exact (continuous_finset_prod _ (fun _ _ => by fun_prop)).sqrt.sqrt

include a in
theorem spare_path (p : Profile U k) (ht : 0 ≤ t) :
    PathBound t (spare p t) 1 (fun m => (spare p m:ℂ)) := by
  refine positive_path (v:=spare p) ht (fun _ _ => spare_nn _ _) ?_ le_rfl
  exact fun _ hx _ _ e => Real.sqrt_le_sqrt
    (Real.sqrt_le_sqrt (partial_ratio _ (energy_range U a) (free p) hx.1 e))

include ax in
theorem toll_pos (p : Profile U k) : 0 < toll p x :=
  Finset.prod_pos fun _ _ => Real.sqrt_pos.mpr (radius_pos ax _)

theorem root_sq (c m : ℝ) : root c m ^ 2 = SeaFour.radius c m :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

#print axioms XuGap.SeaRoster.free
#print axioms XuGap.SeaRoster.spare
#print axioms XuGap.SeaRoster.root
#print axioms XuGap.SeaRoster.toll
#print axioms XuGap.SeaRoster.spare_nn
#print axioms XuGap.SeaRoster.spare_cont
#print axioms XuGap.SeaRoster.spare_path
#print axioms XuGap.SeaRoster.toll_pos
#print axioms XuGap.SeaRoster.root_sq

end XuGap.SeaRoster
