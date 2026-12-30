import Regularity.Ordered

/-!
# Uniform positivity of the ordered pair in every orthonormal frame
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open scoped ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {W : Submodule ℂ H} {F G : H →ₗ[ℂ] H} {J : H → H} {x y : H} {r t : ℝ}


theorem lowerForm.line (b : lowerForm W F r) (h : y ∈ W) (u : ‖y‖ = 1) :
    r ≤ diagonal F y := by
  simpa only [u,one_pow,mul_one] using b y h

theorem lowerForm.reduced (b : lowerForm W G r) (u : 0 ≤ r)
    (p : Partner W J) (l : Lines W J x y) (F : H →ₗ[ℂ] H) :
    r * (diagonal F y)^2 ≤ diagonal G (Regularity.reduced F J x y) := by
  refine le_trans ?_ (b _ (l.direction_mem p _ _ _))
  exact mul_le_mul_of_nonneg_left (l.direction_norm p _ _ _) u

theorem ordered_floor (p : RealForm J F) (q : RealForm J G) (a : Partner W J)
    (l : Lines W J x y) (u : 0 < r) (v : 0 < t)
    (b : lowerForm W F r) (d : lowerForm W G t) :
    ∃ w : ℝ, 2*r*t ≤ w ∧ ordered F G J x y = (w:ℂ) := by
  have h := b.line l.right l.vn
  have k := d.line l.right l.vn
  have n := u.trans_le h
  have z := b.reduced u.le a l F
  have j := d.reduced v.le a l F
  refine ⟨_,?_,ordered_formula p q a x y n⟩
  rw [le_div_iff₀ (sq_pos_of_pos n)]
  calc
    2*r*t*(diagonal F y)^2 =
        r * (t * (diagonal F y)^2) + t * (r * (diagonal F y)^2) := by ring
    _ ≤ _ := add_le_add (mul_le_mul h j (mul_nonneg v.le (sq_nonneg _)) n.le)
        (mul_le_mul k z (mul_nonneg u.le (sq_nonneg _)) (v.le.trans k))

#print axioms XuGap.MagneticGrid.Regularity.lowerForm.line
#print axioms XuGap.MagneticGrid.Regularity.lowerForm.reduced
#print axioms XuGap.MagneticGrid.Regularity.ordered_floor

end XuGap.MagneticGrid.Regularity
