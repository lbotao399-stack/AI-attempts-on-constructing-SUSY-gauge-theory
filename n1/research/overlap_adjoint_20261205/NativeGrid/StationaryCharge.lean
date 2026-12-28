import NativeReality
import NativeRates

/-!
# The spin-reality average prescribed for the stationary Taylor rows
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeStationaryGraph
open XuGap.ActualNativeBandSpinReality (spinSign spinSign_sq)
open XuGap.ActualNativeQOperatorReality (spinSign_rev)
open XuGap.ActualMagneticGraphBound
variable {n : ℕ} [NeZero n] {c g : ℝ} {G : Matrix (FullIndex n) (FullIndex n) ℂ}

def spinAverage (G : Matrix (FullIndex n) (FullIndex n) ℂ) : Matrix (FullIndex n) (FullIndex n) ℂ :=
  fun i j => (G i j + jSign i * star (G (jRev i) (jRev j)) * jSign j) / 2

omit [NeZero n] in
theorem sign_rev (i : FullIndex n) : jSign (jRev i) = -jSign i := by
  simp only [jSign,jRev,spinSign_rev,Complex.ofReal_neg]

omit [NeZero n] in
theorem sign_square (i : FullIndex n) : jSign i*jSign i = 1 :=
  spinSign_sq i.2.2

omit [NeZero n] in
theorem sign_star (i : FullIndex n) : star (jSign i) = jSign i := by simp [jSign]

omit [NeZero n] in
theorem sign_norm (i : FullIndex n) : ‖jSign i‖ = 1 := by
  unfold jSign spinSign
  split <;> norm_num

theorem average_real (G : Matrix (FullIndex n) (FullIndex n) ℂ) :
    nativeReal (spinAverage G) := by
  unfold nativeReal ActualNativeQuaternionicMatrix.jReal
  ext i j
  rw [mul_jMatrix_apply,jMatrix_apply_mul]
  simp only [Matrix.map_apply,spinAverage,jRev_rev,sign_rev,star_div₀,star_add,
    StarMul.star_mul,sign_star,star_star,star_neg,star_ofNat]
  linear_combination (G i (jRev j)*jSign j/2) * sign_square i +
    (jSign i*star (G (jRev i) j)/2) * sign_square j

theorem average_fixed (h : nativeReal G) : spinAverage G = G := by
  ext i j
  have a := congrArg (fun D : Matrix (FullIndex n) (FullIndex n) ℂ => D i (jRev j))
    (show G * jMatrix n = jMatrix n * G.map star from h)
  change (G * jMatrix n) i (jRev j) = (jMatrix n * G.map star) i (jRev j) at a
  rw [mul_jMatrix_apply,jMatrix_apply_mul,jRev_rev,Matrix.map_apply] at a
  rw [spinAverage,←a,mul_assoc,sign_square,mul_one]
  ring

omit [NeZero n] in
theorem average_norm (i j : FullIndex n) :
    ‖spinAverage G i j‖ ≤ (‖G i j‖+‖G (jRev i) (jRev j)‖)/2 := by
  rw [spinAverage,norm_div,show ‖(2:ℂ)‖ = 2 from by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (norm_add_le _ _).trans_eq (by simp [norm_mul,sign_norm])

def revSlots (n : ℕ) : Equiv.Perm (FullIndex n) where
  toFun := jRev
  invFun := jRev
  left_inv := jRev_rev
  right_inv := jRev_rev

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sign_rev
#print axioms XuGap.MagneticGrid.sign_square
#print axioms XuGap.MagneticGrid.sign_star
#print axioms XuGap.MagneticGrid.sign_norm
#print axioms XuGap.MagneticGrid.average_real
#print axioms XuGap.MagneticGrid.average_fixed
#print axioms XuGap.MagneticGrid.average_norm
