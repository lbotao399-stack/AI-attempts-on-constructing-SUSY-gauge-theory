import SeaTrim.Reverse

/-! A common mesh bound without a threshold or any nondegeneracy requirement on the shell. -/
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
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)

def turns (d : ℕ) : ℝ := 1 + 2*(d:ℝ)

theorem turns_nn (d : ℕ) : 0 ≤ turns d := by unfold turns; positivity

include ht hu in
theorem any_atom (f : Fin (2*d) → Row r.geometry.n) (g : ∀ i, FromFrame I F (f i))
    (p : Profile U (2*d)) :
    PathBound t (allowanceAt I r U F t p) (turns d) (SeaSquare.atom r U f p) := by
  by_cases a : gaugeDensity r.beta U = 0
  · exact blank (by simp [allowanceAt,density,a]) (turns_nn _) (by simp [SeaSquare.atom,a])
  have l : movement (ticket t) p ≤ 2*(d:ℝ) := by
    calc
      _ ≤ ∑ _ : Fin (2*d), (1:ℝ) :=
        Finset.sum_le_sum fun i _ => drift_le a (p i).property ht.le
      _ = _ := by simp
  refine inflate (change_cost (packet_path r U ht hu f p a) (add_le_add le_rfl l)) ?_
  exact mul_le_mul_of_nonneg_left
    (dominate (FromFrame I F) (tollK_nn t) (onlyCenter_nn I F t) (entry_le a I F t)
      d f p g) (density_nn r U ht hu)

variable (P : Selection r U I F d)

include ht hu in
theorem any_pick (p : Profile U (2*d)) :
    PathBound t (allowanceAt I r U F t p) (turns d) (pick r U I F P p) := by
  have e := prod_path (multiplier _ (P.unit p) t)
    (any_atom r U I F ht hu _ (P.fromFrame p) p)
  rwa [one_mul,zero_add] at e

include ht hu in
theorem any_band (b : ℝ) (s : ℕ) :
    PathBound t (centerTab r U I F t b d s) (turns d) (totalK r U I F P b s) := by
  rw [centerTab,Finset.mul_sum]
  exact series _ (pick r U I F P) (allowanceAt I r U F t) (turns_nn _)
    fun p _ => any_pick r U I F ht hu P p

#print axioms XuGap.SeaTrim.turns
#print axioms XuGap.SeaTrim.turns_nn
#print axioms XuGap.SeaTrim.any_atom
#print axioms XuGap.SeaTrim.any_pick
#print axioms XuGap.SeaTrim.any_band

end XuGap.SeaTrim
