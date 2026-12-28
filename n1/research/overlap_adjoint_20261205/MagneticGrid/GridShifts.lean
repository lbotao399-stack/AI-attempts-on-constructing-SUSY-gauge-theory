import PlaneSpin
import XuGap.MagneticGammaHermitian947

/-!
# Magnetic translations on the spin array and their centered differences
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {α β : Type} [Fintype α] [Fintype β]
open XuGap.MagneticSpin947 (Spin gamma g1 g2 g3 g4)
open XuGap.MagneticGammaHermitian947 (gammaLI)

abbrev UnitaryStep (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  E ≃ₗᵢ[ℂ] E

abbrev Directions (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Fin 4 → UnitaryStep E

def meanDelta (T : UnitaryStep E) (u : E) : E := (1/2:ℂ) • (T u - T.symm u)
def laplace (T : UnitaryStep E) (u : E) : E := T u - (2:ℂ) • u + T.symm u

def spinOp (f : Spin →L[ℂ] Spin) : Section α →ₗ[ℂ] Section α where
  toFun u := asSite.symm fun x => f (u x)
  map_add' u v := by
    apply PiLp.ext
    intro x
    exact map_add f (u x) (v x)
  map_smul' c u := by
    apply PiLp.ext
    intro x
    exact map_smul f c (u x)

theorem spinOp_apply (f : Spin →L[ℂ] Spin) (u : Section α) (x : α) :
    spinOp f u x = f (u x) := rfl

theorem spinOp_norm (f : Spin →L[ℂ] Spin) (u : Section α) :
    ‖spinOp f u‖ ≤ ‖f‖ * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_le_sum
  intro x _
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (f.le_opNorm _) _

def discreteSlash (T : Directions (Section α)) (u : Section α) :=
  ∑ i, spinOp (gammaLI i).toContinuousLinearMap (meanDelta (T i) u)

theorem discreteSlash_apply (T : Directions (Section α)) (u : Section α) (x : α) :
    discreteSlash T u x = ∑ i, gamma i (meanDelta (T i) u x) := by
  rw [discreteSlash,Fin.sum_univ_four,Fin.sum_univ_four]
  rfl

def weightedStep (p : Equiv.Perm α) (z : α → ℂ) (h : ∀ i, ‖z i‖=1) :
    UnitaryStep (Section α) where
  toFun v := asSite.symm fun i => z i • v (p i)
  invFun v := asSite.symm fun i => (z (p.symm i))⁻¹ • v (p.symm i)
  left_inv v := by
    apply PiLp.ext
    intro i
    change (z _)⁻¹ • z _ • v (p (p.symm i)) = v i
    rw [Equiv.apply_symm_apply,inv_smul_smul₀ (norm_ne_zero_iff.mp (by rw [h]; norm_num))]
  right_inv v := by
    apply PiLp.ext
    intro i
    change z i • (z (p.symm (p i)))⁻¹ • v (p.symm (p i)) = v i
    rw [Equiv.symm_apply_apply,smul_inv_smul₀ (norm_ne_zero_iff.mp (by rw [h]; norm_num))]
  map_add' u v := by
    apply PiLp.ext
    intro i
    exact smul_add (z i) (u (p i)) (v (p i))
  map_smul' c u := by
    apply PiLp.ext
    intro i
    exact smul_comm (z i) c (u (p i))
  norm_map' v := by
    apply le_antisymm_iff.mpr
    have a : ‖(asSite.symm (fun i => z i • v (p i)) : Section α)‖^2 = ‖v‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,←Equiv.sum_comp p (fun x => ‖v x‖^2)]
      apply sum_congr rfl
      intro i _
      change ‖z i • v (p i)‖^2 = _
      rw [norm_smul,h,one_mul]
    exact ⟨le_of_sq_le_sq a.le (norm_nonneg _),le_of_sq_le_sq a.ge (norm_nonneg _)⟩

theorem weighted_apply (p : Equiv.Perm α) (z : α → ℂ) (h : ∀ i, ‖z i‖=1)
    (u : Section α) (i : α) : weightedStep p z h u i = z i • u (p i) := rfl

theorem weighted_back (p : Equiv.Perm α) (z : α → ℂ) (h : ∀ i, ‖z i‖=1)
    (u : Section α) (i : α) :
    (weightedStep p z h).symm u i = (z (p.symm i))⁻¹ • u (p.symm i) := rfl

theorem weighted_spin (p : Equiv.Perm α) (z : α → ℂ) (h : ∀ i, ‖z i‖=1)
    (f : Spin →L[ℂ] Spin) (u : Section α) :
    weightedStep p z h (spinOp f u) = spinOp f (weightedStep p z h u) := by
  apply PiLp.ext
  intro i
  rw [weighted_apply,spinOp_apply,spinOp_apply,weighted_apply,map_smul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spinOp_apply
#print axioms XuGap.MagneticGrid.spinOp_norm
#print axioms XuGap.MagneticGrid.discreteSlash_apply
#print axioms XuGap.MagneticGrid.weighted_apply
#print axioms XuGap.MagneticGrid.weighted_back
#print axioms XuGap.MagneticGrid.weighted_spin
