import Su2Joint.Uniform
import Su2Block.Noise
import XuGap.WardGramAbsolute

/-! Noise in one factor of a single exterior algebra, with an arbitrary target including untouched odd tags. Pure noise has the actual mass-one Gaussian law. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra
variable {I J : Type}

abbrev Split (n : ℕ) (J : Type) := Test (Slot n) × Test J
abbrev Polynomial (n : ℕ) (J : Type) := ExteriorAlgebra ℂ (Split n J)

def center (n : ℕ) (J : Type) : Test (Slot n) →ₗ[ℂ] Split n J := LinearMap.inl ℂ _ _
def keep (n : ℕ) (J : Type) : Test J →ₗ[ℂ] Split n J := LinearMap.inr ℂ _ _
def cov (n : ℕ) (J : Type) : LinearMap.BilinForm ℂ (Split n J) :=
  (contactForm n).comp (LinearMap.fst ℂ _ _) (LinearMap.fst ℂ _ _)

theorem cov_skew (n : ℕ) (J : Type) :
    (-cov n J).toQuadraticMap = (0 : QuadraticForm ℂ (Split n J)) - 0 := by
  ext u
  change -contactForm n u.1 u.1 = _
  have h := contact_flip u.1 u.1
  have hz : contactForm n u.1 u.1 = 0 := by
    exact (mul_eq_zero.mp (show (2:ℂ) * contactForm n u.1 u.1 = 0 by
      rw [two_mul,← sub_neg_eq_add,← h,sub_self])).resolve_left (by norm_num)
  rw [hz,neg_zero,sub_zero]
  rfl

def expectation (n : ℕ) (J : Type) : Polynomial n J →ₗ[ℂ] Bra J :=
  (ExteriorAlgebra.map (LinearMap.snd ℂ _ _)).toLinearMap.comp (changeForm (cov_skew n J))

theorem expect_one (n : ℕ) (J : Type) : expectation n J 1 = 1 := by
  simp only [expectation,LinearMap.comp_apply,changeForm_one,AlgHom.toLinearMap_apply,map_one]

theorem expect_step (w : Split n J) (p : Polynomial n J) :
    expectation n J (ι _ w * p) = gen w.2 * expectation n J p +
      expectation n J (contractLeft (cov n J w) p) := by
  have h := changeForm_ι_mul (cov_skew n J) w p
  rw [show (-cov n J) w = -(cov n J w) from rfl,← changeForm_contractLeft,
    map_neg,LinearMap.neg_apply,map_neg,sub_neg_eq_add] at h
  simp only [expectation,LinearMap.comp_apply,h,AlgHom.toLinearMap_apply,map_add,map_mul,
    ExteriorAlgebra.map_apply_ι]
  rfl

theorem keep_step (u : Test J) (p : Polynomial n J) :
    expectation n J (ι _ (keep n J u) * p) = gen u * expectation n J p := by
  have h : cov n J (keep n J u) = 0 := by
    apply LinearMap.ext
    intro w
    change contactForm n 0 w.1 = 0
    rw [map_zero,LinearMap.zero_apply]
  rw [expect_step,h,map_zero,LinearMap.zero_apply,map_zero,add_zero]
  rfl

theorem center_delete (u : Test (Slot n)) (p : Bra (Slot n)) :
    contractLeft (cov n J (center n J u)) (ExteriorAlgebra.map (center n J) p) =
      ExteriorAlgebra.map (center n J) (contractLeft (contactForm n u) p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z => rw [AlgHom.commutes,contractLeft_algebraMap,contractLeft_algebraMap,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a v ha =>
    rw [map_mul (ExteriorAlgebra.map (center n J)),ExteriorAlgebra.map_apply_ι,
      contractLeft_ι_mul,ha,contractLeft_ι_mul,map_sub,map_smul,
      map_mul (ExteriorAlgebra.map (center n J)),ExteriorAlgebra.map_apply_ι]
    rfl

end XuGap.Su2Construction.Joint
end
