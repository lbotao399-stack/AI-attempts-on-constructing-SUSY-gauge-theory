import SeaRoster.Colour

/-! A frame of rows, with unit synthesis coefficients independently chosen at each use. -/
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
variable {ι : Type*} (I : Finset ι) (F : ι → Row n)
def FromFrame (f : Row n) : Prop :=
  ∃ v : ι → ℂ, (∑ i ∈ I, ‖v i‖^2 ≤ 1) ∧ f = synthesis I F v

def area (U : Config n) (c : ℝ) :=
  ∑ i ∈ I, SeaLocal.component U (SeaRows.dual (F i)) c ^ 2

theorem area_nn (U : Config n) (c : ℝ) : 0 ≤ area I F U c :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem area_total (U : Config n) :
    ∑ c ∈ spectrumRows U, area I F U c = ∑ i ∈ I, ‖col (F i)‖^2 := by
  unfold area SeaLocal.component
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [parseval,dual_norm]

theorem area_cap (U : Config n) (c : ℝ) {f : Row n} (u : FromFrame I F f) :
    SeaLocal.component U (SeaRows.dual f) c ^ 2 ≤ area I F U c := by
  obtain ⟨v, w, rfl⟩ := u
  simp only [area,SeaLocal.component,dual_sum,map_sum,map_smul]
  exact SeaIsotropy.contraction I v _ w

omit [NeZero n] in
theorem fixed_frame {i : ι} (hi : i ∈ I) : FromFrame I F (F i) := by
  refine ⟨fun j => if j = i then 1 else 0,?_,?_⟩
  · simp [ite_pow,apply_ite (fun z : ℂ => ‖z‖),hi]
  simp [synthesis,ite_smul,hi]

#print axioms XuGap.SeaRoster.FromFrame
#print axioms XuGap.SeaRoster.area
#print axioms XuGap.SeaRoster.area_nn
#print axioms XuGap.SeaRoster.area_total
#print axioms XuGap.SeaRoster.area_cap
#print axioms XuGap.SeaRoster.fixed_frame

end XuGap.SeaRoster
