import Regularity.Partner

/-!
# Eliminate the two partner coordinates against the first source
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


def direction (x y : H) (J : H → H) (b : ℝ) (c d : ℂ) : H :=
  (b:ℂ) • x - conj c • y - conj d • J y

theorem Lines.direction_mem (l : Lines W J x y) (p : Partner W J) (b : ℝ) (c d : ℂ) :
    direction x y J b c d ∈ W :=
  W.sub_mem (W.sub_mem (W.smul_mem _ l.left) (W.smul_mem _ l.right))
    (W.smul_mem _ (p.stable y l.right))

theorem Lines.direction_norm (l : Lines W J x y) (p : Partner W J) (b : ℝ) (c d : ℂ) :
    b^2 ≤ ‖direction x y J b c d‖^2 := by
  have e : ⟪x,direction x y J b c d⟫_ℂ = (b:ℂ) := by
    rw [direction,inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,
      inner_smul_right,l.left_orthogonal,l.right_orthogonal p,inner_self_eq_norm_sq_to_K,l.un]
    simp
  have h := norm_inner_le_norm (𝕜:=ℂ) x (direction x y J b c d)
  rw [e,l.un,one_mul,Complex.norm_real,Real.norm_eq_abs] at h
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

def elimEntry (a b s : ℝ) (u v c d : ℂ) : ℂ :=
  (s:ℂ)^2 * a - (s:ℂ)*(u*conj c + c*conj u + v*conj d + d*conj v) +
    (b:ℂ)*(c*conj c + d*conj d)

theorem RealForm.evaluate (p : RealForm J F) (a : Partner W J) (x y : H)
    (s : ℝ) (c d : ℂ) :
    ⟪direction x y J s c d,F (direction x y J s c d)⟫_ℂ =
    elimEntry (⟪x,F x⟫_ℂ).re (⟪y,F y⟫_ℂ).re s ⟪x,F y⟫_ℂ ⟪x,F (J y)⟫_ℂ c d := by
  have r := p.twice a y y
  rw [p.hermitian] at r
  have z : ⟪J y,F y⟫_ℂ = 0 := by rw [←p.hermitian,p.cross a,map_zero]
  simp only [direction,map_sub,map_smul,inner_sub_right,inner_smul_right,
    inner_sub_left,inner_smul_left,Complex.conj_ofReal,starRingEnd_self_apply]
  rw [p.cross a,z,r,←p.hermitian x y,←p.hermitian x (J y),elimEntry,←p.real,←p.real]
  ring

#print axioms XuGap.MagneticGrid.Regularity.direction
#print axioms XuGap.MagneticGrid.Regularity.Lines.direction_mem
#print axioms XuGap.MagneticGrid.Regularity.Lines.direction_norm
#print axioms XuGap.MagneticGrid.Regularity.elimEntry
#print axioms XuGap.MagneticGrid.Regularity.RealForm.evaluate

end XuGap.MagneticGrid.Regularity
