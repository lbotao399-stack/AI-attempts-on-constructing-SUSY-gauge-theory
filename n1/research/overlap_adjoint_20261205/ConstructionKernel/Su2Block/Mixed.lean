import Su2Block.Normal

/-! Fine and noise generators in one exterior algebra. Only the noise component is contracted. Odd fine coefficients remain in their original order. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

variable {m : ℕ}

abbrev Mixed (n m : ℕ) := Test (Slot n) × Test (Slot m)

abbrev Combined (n m : ℕ) := ExteriorAlgebra ℂ (Mixed n m)

def includeFine (n m : ℕ) : Test (Slot m) →ₗ[ℂ] Mixed n m :=
  LinearMap.inr ℂ _ _

def jointRow (T : Test (Slot n) →ₗ[ℂ] Test (Slot m)) : Test (Slot n) →ₗ[ℂ] Mixed n m :=
  LinearMap.id.prod T

def noise (n m : ℕ) : LinearMap.BilinForm ℂ (Mixed n m) :=
  (contactForm n).comp (LinearMap.fst ℂ _ _) (LinearMap.fst ℂ _ _)

theorem noise_alternating (n m : ℕ) (z : ℂ) :
    (z • noise n m).toQuadraticMap =
      (0 : QuadraticForm ℂ (Mixed n m)) - 0 := by
  ext u
  change z • contactForm n u.1 u.1 = _
  have h := contact_flip u.1 u.1
  have he : contactForm n u.1 u.1 = 0 := by
    refine (mul_eq_zero.mp (show (2:ℂ) * contactForm n u.1 u.1 = 0 by
      rw [two_mul,← sub_neg_eq_add,← h,sub_self])).resolve_left (by norm_num)
  rw [he,smul_zero,sub_zero]
  rfl

def integrateNoise (n m : ℕ) (c : ℂ) : Combined n m →ₗ[ℂ] Bra (Slot m) :=
  (ExteriorAlgebra.map (LinearMap.snd ℂ _ _)).toLinearMap.comp
    (changeForm (noise_alternating n m (-c)))

theorem integrate_one (n m : ℕ) (c : ℂ) : integrateNoise n m c 1 = 1 := by
  simp only [integrateNoise,LinearMap.comp_apply,changeForm_one,AlgHom.toLinearMap_apply,map_one]

theorem integrate_step (c : ℂ) (w : Mixed n m) (p : Combined n m) :
    integrateNoise n m c (ι _ w * p) = gen w.2 * integrateNoise n m c p +
      c • integrateNoise n m c (contractLeft (noise n m w) p) := by
  have hw := changeForm_ι_mul (noise_alternating n m (-c)) w p
  rw [show ((-c) • noise n m) w = (-c) • noise n m w from rfl,
    ← changeForm_contractLeft,map_smul,LinearMap.smul_apply,map_smul,neg_smul,sub_neg_eq_add] at hw
  simp only [integrateNoise,LinearMap.comp_apply,hw,AlgHom.toLinearMap_apply,map_add,map_smul,
    map_mul,ExteriorAlgebra.map_apply_ι]
  rfl

end XuGap.Su2Construction.Block
end
