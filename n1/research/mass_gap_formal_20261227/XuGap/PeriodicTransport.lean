import XuGap.MagneticAction

/-!
# Adjoint parallel transport with periodic spin

In the Haar-translated variables the bare links already include
the two colour seams. The central defect drops out of the square
identity used to control the Wilson commutators.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm Quaternion ComplexConjugate
namespace XuGap

variable {n : ℕ}

theorem plainLink_square (U : BoxGauge n) (x : BoxSite n) (i j : Fin 4) :
    adjColor (U (x,i)) * adjColor (U (nextSite x i,j)) =
      adjColor (squarePath U x i j) *
        (adjColor (U (x,j)) * adjColor (U (nextSite x j,i))) := by
  rw [← adjColor_mul, ← adjColor_mul, ← adjColor_mul, squarePath]
  simp [mul_assoc]

variable [NeZero n]

def plainShift (U : BoxGauge n) (i : Fin 4) : Matrix (SiteColor n) (SiteColor n) ℂ :=
  edgeMatrix (fun x => nextSite x i) (fun x => adjColor (U (x,i)))

theorem plainShift_unitary (U : BoxGauge n) (i : Fin 4) :
    plainShift U i ∈ unitary _ :=
  edgeMatrix_unitary (Equiv.addRight (Pi.single i 1)) _ (fun x => adjColor_unitary (U (x,i)))

omit [NeZero n] in
theorem plainShift_real (U : BoxGauge n) (i : Fin 4) (a b : SiteColor n) :
    conj (plainShift U i a b) = plainShift U i a b := by
  simp only [plainShift, edgeMatrix, of_apply]
  split
  · apply adjColor_real
  · simp

omit [NeZero n] in
theorem plainShift_continuous (i : Fin 4) :
    Continuous (fun U : BoxGauge n => plainShift U i) := by
  apply edgeMatrix_continuous
  intro x a b
  have h : Continuous (fun U : BoxGauge n => adjColor (U (x,i))) :=
    adjColor_continuous.comp (continuous_apply _)
  exact (continuous_apply b).comp ((continuous_apply a).comp h)

theorem plainShift_square (U : BoxGauge n) (i j : Fin 4) :
    plainShift U i * plainShift U j = adjFace U i j * (plainShift U j * plainShift U i) := by
  simp only [plainShift, adjFace, edgeMatrix_mul, Function.comp_def, id_eq,
    nextSite_commute _ i j, plainLink_square U _ i j]

theorem magnetic_adjFace_small {U : BoxGauge n} {β : ℝ} (hu : magneticDensity β U ≠ 0)
    {i j : Fin 4} (h : i ≠ j) : ‖adjFace U i j - 1‖ ≤ 1 / 60 := by
  apply edgeMatrix_diag_sub_one _ (by norm_num)
  intro x
  rw [← magneticSquare_adj]
  apply (adjColor_norm _).trans
  linarith [magneticDensity_cap hu x i j h]

theorem plainShift_switch {U : BoxGauge n} {β : ℝ} (hu : magneticDensity β U ≠ 0)
    {i j : Fin 4} (h : i ≠ j) :
    ‖plainShift U i * plainShift U j - plainShift U j * plainShift U i‖ ≤ 1 / 60 := by
  have ha := (unitary (Matrix (SiteColor n) (SiteColor n) ℂ)).mul_mem
    (plainShift_unitary U j) (plainShift_unitary U i)
  rw [plainShift_square U i j, ← sub_one_mul, CStarRing.norm_mul_mem_unitary _ ha]
  exact magnetic_adjFace_small hu h

theorem plainShift_flat (i j : Fin 4) : Commute (plainShift (magneticBox n) i)
    (plainShift (magneticBox n) j) := by
  by_cases h : i = j
  · rw [h]
  · unfold Commute SemiconjBy
    rw [plainShift_square]
    simp only [adjFace, magneticBox_square _ h, magneticFace_adj, edgeMatrix_id, one_mul]

theorem plainShift_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) (i : Fin 4) :
    plainShift (gaugeChange g U) i = colorGauge g * plainShift U i * star (colorGauge g) := by
  have hid : ∀ x y : BoxSite n, id x = y ↔ id y = x := fun _ _ => eq_comm
  unfold colorGauge plainShift
  simp only [edgeMatrix_star _ _ hid, edgeMatrix_mul, id_eq,
    Function.comp_def, gaugeChange, adjColor_mul, adjColor_star]

theorem plainShift_flat_switch (i j : Fin 4) :
    ‖plainShift (magneticBox n) i * plainShift (magneticBox n) j - plainShift (magneticBox n) j * plainShift (magneticBox n) i‖ ≤ 0 := by
  rw [(plainShift_flat i j).eq, sub_self, norm_zero]

end XuGap

#print axioms XuGap.plainLink_square
#print axioms XuGap.plainShift_unitary
#print axioms XuGap.plainShift_real
#print axioms XuGap.plainShift_continuous
#print axioms XuGap.plainShift_square
#print axioms XuGap.magnetic_adjFace_small
#print axioms XuGap.plainShift_switch
#print axioms XuGap.plainShift_flat
#print axioms XuGap.plainShift_gauge
#print axioms XuGap.plainShift_flat_switch
