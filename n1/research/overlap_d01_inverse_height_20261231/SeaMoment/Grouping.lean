import SeaRatio.Result

/-! Factor the original Gram product by distinct singular heights, counting whole repeated eigenspaces. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}

def copies (U : Config n) (c : ℝ) :=
  (Finset.univ.filter fun j => energyEigen U j = c^2).card

theorem count_eq (U : Config n) (c : ℝ) : count U c = (copies U c : ℝ) := by
  simp only [count_diagonal,copies,← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul,mul_one]

theorem root_fibre (U : Config n) (hc : 0 ≤ c) :
    (Finset.univ.filter fun j => Real.sqrt (energyEigen U j) = c) =
      Finset.univ.filter fun j => energyEigen U j = c^2 := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Real.sqrt_eq_iff_eq_sq (energy_eigen_nonnegative U j) hc

theorem grouped (U : Config n) (f : ℝ → ℝ) :
    ∏ c ∈ spectrumRows U, f c ^ copies U c =
      ∏ j, f (Real.sqrt (energyEigen U j)) := by
  have e : ∀ j ∈ (Finset.univ : Finset (Slot n)), Real.sqrt (energyEigen U j) ∈ spectrumRows U :=
    fun j hj => Finset.mem_image.mpr ⟨j,hj,rfl⟩
  rw [← Finset.prod_fiberwise_of_maps_to' (g:=fun j => Real.sqrt (energyEigen U j)) e f]
  exact Finset.prod_congr rfl fun c hc => by
    rw [root_fibre U (height_nonneg hc), Finset.prod_const,copies]

theorem pf_product (adm : gaugeDensity β U ≠ 0) (x : ℝ) :
    (vacuum U x).re ^ 4 = ∏ c ∈ spectrumRows U, cost x c ^ copies U c := by
  obtain ⟨P,hp,he⟩ := native_fourth U adm
  rw [fourth_root (energyEigen U) hp he,grouped]
  exact Finset.prod_congr rfl fun j _ => by
    rw [cost_eq,Real.sq_sqrt (energy_eigen_nonnegative U j)]

theorem interior_copies (adm : gaugeDensity β U ≠ 0) (hl : 0 < c) (hu : c < 1) :
    4 ∣ copies U c := native_multiplicity U adm _ (sq_pos_of_pos hl) (by nlinarith)

#print axioms XuGap.SeaMoment.copies
#print axioms XuGap.SeaMoment.count_eq
#print axioms XuGap.SeaMoment.root_fibre
#print axioms XuGap.SeaMoment.grouped
#print axioms XuGap.SeaMoment.pf_product
#print axioms XuGap.SeaMoment.interior_copies

end XuGap.SeaMoment
