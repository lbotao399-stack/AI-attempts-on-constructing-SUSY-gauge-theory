import SeaRows.Weights
import SeaRows.Chirality

/-! The exact positive diagonal tested at a Weyl row, before inclusion of the common vacuum. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

include h in
theorem real_diagonal (x : Vec n) :
    (⟪x,act (center U m) x⟫_ℂ).re = m * ‖act (star (center U m)) x‖^2 := by
  have t := congrArg (fun A : Op n => ⟪x,act A x⟫_ℂ) (positive_square h)
  dsimp only at t
  have add (A B : Op n) : act (A+B) x = act A x + act B x := by
    simp only [act,map_add,LinearMap.add_apply]
  rw [add,inner_add_right,apply_smul,inner_smul_right,adj_square,
    ← adj_left (star (center U m)),star_star,← inner_conj_symm] at t
  have e := congrArg Complex.re t
  simp only [Complex.add_re,Complex.conj_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat] at e
  rw [← inner_conj_symm,Complex.conj_re]
  linarith

def Weyl (x : Vec n) (s : ℝ) : Prop :=
  s^2 = 1 ∧ act chir x = (s:ℂ) • x

include h in
theorem diagonal_adjoint {x : Vec n} {s : ℝ} (w : Weyl x s) :
    ⟪x,act (star (center U m)) x⟫_ℂ = ⟪x,act (center U m) x⟫_ℂ := by
  have move (y : Vec n) : ⟪x,act chir y⟫_ℂ = ⟪act chir x,y⟫_ℂ := by
    rw [← adj_left,actual_chir_star]
  rw [center_chir h,apply_mul,apply_mul,move,w.2,map_smul,inner_smul_left,inner_smul_right,
    ← mul_assoc]
  have t : (s:ℂ)*(s:ℂ) = 1 := by exact_mod_cast (by simpa [pow_two] using w.1 : s*s=1)
  simp [t]

include h in
theorem weyl_scalar {x : Vec n} {s : ℝ} (w : Weyl x s) :
    ⟪x,act (center U m) x⟫_ℂ = ((m * ‖act (star (center U m)) x‖^2 : ℝ):ℂ) := by
  have t := diagonal_adjoint h w
  rw [← adj_left (star (center U m)),star_star,← inner_conj_symm] at t
  apply Complex.ext
  · exact real_diagonal h x
  · have q := congrArg Complex.im t
    simp only [Complex.conj_im] at q
    rw [Complex.ofReal_im]
    linarith

#print axioms XuGap.SeaRows.real_diagonal
#print axioms XuGap.SeaRows.Weyl
#print axioms XuGap.SeaRows.diagonal_adjoint
#print axioms XuGap.SeaRows.weyl_scalar

end XuGap.SeaRows
