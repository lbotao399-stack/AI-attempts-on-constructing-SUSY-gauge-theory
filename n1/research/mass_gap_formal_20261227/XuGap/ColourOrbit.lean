import XuGap.OriginModes
import XuGap.SourceIntegral

/-!
# Colour rotations of the eight source rows

The transformed rows depend on the gauge function only at the
origin. Averaging a single colour frame is therefore sufficient.
-/

noncomputable section
open Matrix Equiv MeasureTheory
open scoped Kronecker
namespace XuGap

variable {n : ℕ} [NeZero n]

theorem fullGauge_mul (g h : BoxSite n → GaugeSU) :
    fullGauge (g * h) = fullGauge g * fullGauge h := by
  simp only [fullGauge, ← mul_kronecker_mul, one_mul, colorGauge, edgeMatrix_mul,
    Pi.mul_apply, adjColor_mul, Function.comp_id, id_eq]

theorem originRows_gauge_apply (g : BoxSite n → GaugeSU) (k : Paired ChiralPair)
    (s : ChiralPair) (x : BoxSite n) (j : Fin 3) :
    (coordinateRows (originModes n) * fullGauge g) k (s,x,j) =
      (if k.1 = s then (if 0 = x then adjColor (g 0) k.2.succ j else 0) else 0) := by
  have hh : coordinateRows (originModes n) * fullGauge g =
      (fullGauge g).submatrix (originModes n) id := by
    simpa only [coordinateRows, one_mul, submatrix_id_id] using
      (submatrix_mul (1 : CBlock (FullSlot n)) (fullGauge g) (originModes n)
        id id Function.bijective_id).symm
  rw [hh, submatrix_apply, originModes, fullGauge, identity_kronecker_edge]
  simp only [colorGauge, edgeMatrix, of_apply, id_eq]

def rotatedRows (n : ℕ) [NeZero n] (u : GaugeSU) :
    Matrix (Paired ChiralPair) (FullSlot n) ℂ :=
  coordinateRows (originModes n) * fullGauge (fun _ => u)

theorem rotatedRows_continuous (n : ℕ) [NeZero n] : Continuous (rotatedRows n) := by
  apply continuous_matrix
  rintro k ⟨s,x,j⟩
  simp only [rotatedRows, originRows_gauge_apply]
  split
  · split
    · exact (continuous_apply _).comp ((continuous_apply _).comp adjColor_continuous)
    · exact continuous_const
  · exact continuous_const

theorem rotatedRows_gauge (g : BoxSite n → GaugeSU) (u : GaugeSU) :
    rotatedRows n u * fullGauge g = rotatedRows n (u * g 0) := by
  rw [rotatedRows, Matrix.mul_assoc, ← fullGauge_mul]
  ext k ⟨s,x,j⟩
  rw [rotatedRows, originRows_gauge_apply, originRows_gauge_apply]
  rfl

theorem rotatedRows_mean (eP : Type*) [Fintype eP] [DecidableEq eP]
    (e : (ChiralPair ⊕ eP) ≃ MajoranaPairs n) (β : ℝ) (u : GaugeSU) :
    sourceMean e β (fun _ => 1) (fun _ => rotatedRows n u) =
      sourceMean e β (fun _ => 1) (fun _ => coordinateRows (originModes n)) :=
  (sourceMean_gauge e β (fun _ => u) (fun _ => 1) (fun _ => coordinateRows (originModes n))).symm

end XuGap

#print axioms XuGap.fullGauge_mul
#print axioms XuGap.originRows_gauge_apply
#print axioms XuGap.rotatedRows_continuous
#print axioms XuGap.rotatedRows_gauge
#print axioms XuGap.rotatedRows_mean
