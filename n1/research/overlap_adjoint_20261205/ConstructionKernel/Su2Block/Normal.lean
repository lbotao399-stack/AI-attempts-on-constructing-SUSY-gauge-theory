import Su2Block.Centered

/-! The adjoint kernel acts on the entire test algebra. The mean matrix may be rectangular. The Wick parameter has the opposite sign from the covariance in the first-letter recursion. -/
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

def pull (M : Matrix (Slot n) (Slot m) ℂ) (c : ℂ) :
    Bra (Slot n) →ₗ[ℂ] Bra (Slot m) :=
  (ExteriorAlgebra.map M.vecMulLinear).toLinearMap.comp (wick n (-c)).toLinearMap

theorem pull_apply (M : Matrix (Slot n) (Slot m) ℂ) (c : ℂ) (p : Bra (Slot n)) :
    pull M c p = ExteriorAlgebra.map M.vecMulLinear (wick n (-c) p) := rfl

theorem pull_unit (M : Matrix (Slot n) (Slot m) ℂ) (c : ℂ) :
    pull M c 1 = 1 := by rw [pull_apply,wick_one,map_one]

theorem pull_letter (M : Matrix (Slot n) (Slot m) ℂ) (c : ℂ) (u : Test (Slot n)) :
    pull M c (gen u) = gen (u ᵥ* M) := by
  rw [pull_apply,wick_letter]
  exact ExteriorAlgebra.map_apply_ι _ _

theorem pull_rule (M : Matrix (Slot n) (Slot m) ℂ) (c : ℂ) (u : Test (Slot n))
    (p : Bra (Slot n)) :
    pull M c (gen u * p) = gen (u ᵥ* M) * pull M c p +
      c • pull M c (contractLeft (contactForm n u) p) := by
  simp only [pull_apply,wick_step,map_sub,map_add,map_mul,map_smul,neg_smul,sub_neg_eq_add]
  rw [show ExteriorAlgebra.map M.vecMulLinear (gen u) = gen (u ᵥ* M)
    from ExteriorAlgebra.map_apply_ι _ _]

theorem pull_pair (M : Matrix (Slot n) (Slot m) ℂ) (c : ℂ) (u v : Test (Slot n)) :
    pull M c (gen u * gen v) =
      gen (u ᵥ* M) * gen (v ᵥ* M) + (c * contactForm n u v) • (1 : Bra (Slot m)) := by
  rw [pull_apply,wick_pair,map_sub,map_mul,map_smul,map_one,neg_mul,neg_smul,sub_neg_eq_add]
  simp only [gen,ExteriorAlgebra.map_apply_ι,Matrix.vecMulLinear_apply]

theorem pull_unique (M : Matrix (Slot n) (Slot m) ℂ) (c : ℂ)
    (L : Bra (Slot n) →ₗ[ℂ] Bra (Slot m)) (h : L 1 = 1)
    (hr : ∀ u p, L (gen u * p) =
      gen (u ᵥ* M) * L p + c • L (contractLeft (contactForm n u) p)) :
    L = pull M c := by
  have hw (p : Bra (Slot n)) : L (wick n c p) = ExteriorAlgebra.map M.vecMulLinear p := by
    induction p using CliffordAlgebra.left_induction with
    | algebraMap z =>
      rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,wick_one,map_smul,h,
        Algebra.algebraMap_eq_smul_one]
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
    | ι_mul a u ha =>
      change L (wick n c (gen u * a)) = ExteriorAlgebra.map M.vecMulLinear (gen u * a)
      rw [wick_left,map_sub,map_smul,hr,add_sub_cancel_right,ha,map_mul]
      exact congrArg (· * ExteriorAlgebra.map M.vecMulLinear a) (ExteriorAlgebra.map_apply_ι M.vecMulLinear u).symm
  apply LinearMap.ext
  intro p
  have he := hw (wick n (-c) p)
  have hc := wick_cancel (-c) p
  rw [neg_neg] at hc
  rw [hc] at he
  exact he

end XuGap.Su2Construction.Block
end
