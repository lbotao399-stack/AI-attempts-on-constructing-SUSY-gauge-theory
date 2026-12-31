import SeaMeasured.Gram

/-! A transported coordinate and any scalar phase still have the original endpoint spin. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
variable {n : ℕ} [NeZero n] {x y : Site n} (p : Walk x y)
variable (i : Fin 4) (b : Fin 3) (α : ℂ)
def colours (y : Site n) (i : Fin 4) : Finset (Slot n) :=
  Finset.univ.image fun c : Fin 3 => (y,i,c)

omit [NeZero n] in
theorem three_slots (y : Site n) (i : Fin 4) : ((colours y i).card : ℝ) ≤ 3 := by
  have a : (colours y i).card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
  simpa using (show ((colours y i).card : ℝ) ≤ ((Finset.univ : Finset (Fin 3)).card : ℝ)
    from by exact_mod_cast a)

theorem confined (U : Config n) :
    Confined (colours y i) (α • segment p i b U) := by
  rintro ⟨z,k,c⟩ h
  have a : ¬(z = y ∧ i = k) := by
    rintro ⟨rfl,rfl⟩
    exact h (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩)
  simp only [Pi.smul_apply,SeaRoots.segment,slotRow,if_neg a,smul_zero]

omit [NeZero n] in
theorem block_weyl {f : Row n} (hf : Confined (colours y i) f) :
    Weyl (dual f) (signSpin i) := by
  refine ⟨by fin_cases i <;> norm_num [signSpin],?_⟩
  rw [chir_as_diag]
  ext j
  change (Matrix.diagonal (fun j : Slot n => (signSpin j.2.1 : ℂ)) *ᵥ star f) j =
    (signSpin i:ℂ) * star (f j)
  rw [Matrix.mulVec_diagonal,Pi.star_apply]
  by_cases e : j ∈ colours y i
  · rcases Finset.mem_image.mp e with ⟨c,_,rfl⟩
    rfl
  · rw [hf j e,star_zero,mul_zero,mul_zero]

#print axioms XuGap.SeaMeasured.colours
#print axioms XuGap.SeaMeasured.three_slots
#print axioms XuGap.SeaMeasured.confined
#print axioms XuGap.SeaMeasured.block_weyl

end XuGap.SeaMeasured
