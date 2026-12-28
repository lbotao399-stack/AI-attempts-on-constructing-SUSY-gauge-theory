import XuGap.PauliAlgebra
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Module

/-!
# A charge-symmetric square root near the identity

The fixed point of X ↦ (Z - X²)/2 in the ball of radius ‖Z‖
is obtained inside the closed linear constraint Xᵀ C = C X.
The result is a congruence of the original form by an invertible
matrix. No square root of a determinant enters its definition.
-/

noncomputable section
open Matrix Set
open scoped Matrix.L2OpNorm NNReal
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S]

def rootIteration (Z X : CBlock S) : CBlock S := (1/2 : ℝ) • (Z - X * X)

theorem rootIteration_bound (Z X : CBlock S) (hz : ‖Z‖ < 1) (hx : ‖X‖ ≤ ‖Z‖) :
    ‖rootIteration Z X‖ ≤ ‖Z‖ := by
  have ha := mul_le_mul hx hx (norm_nonneg X) (norm_nonneg Z)
  rw [rootIteration, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  nlinarith [norm_sub_le Z (X * X), norm_mul_le X X, norm_nonneg Z]

theorem rootIteration_contract (Z X Y : CBlock S) (hx : ‖X‖ ≤ ‖Z‖) (hy : ‖Y‖ ≤ ‖Z‖) :
    dist (rootIteration Z X) (rootIteration Z Y) ≤ ‖Z‖ * dist X Y := by
  have he : (Z - X * X) - (Z - Y * Y) = Y * (Y - X) + (Y - X) * X := by
    rw [mul_sub, sub_mul]
    abel
  rw [dist_eq_norm, dist_eq_norm, rootIteration, rootIteration, ← smul_sub, he,
    norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)), norm_sub_rev X Y]
  have ha := (norm_mul_le Y (Y-X)).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have hb := (norm_mul_le (Y-X) X).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  linarith [norm_add_le (Y * (Y-X)) ((Y-X) * X)]

theorem rootIteration_charge {Z C X : CBlock S} (hz : Zᵀ * C = C * Z) (hx : Xᵀ * C = C * X) :
    (rootIteration Z X)ᵀ * C = C * rootIteration Z X := by
  rw [rootIteration, transpose_smul, transpose_sub, transpose_mul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, sub_mul, mul_sub, hz, mul_assoc, hx, ← mul_assoc, hx, mul_assoc]

theorem charge_small_root {Z C : CBlock S}
    (hz : ‖Z‖ < 1) (hc : Zᵀ * C = C * Z) :
    ∃ X : CBlock S, ‖X‖ ≤ ‖Z‖ ∧ Xᵀ * C = C * X ∧ rootIteration Z X = X := by
  let s := {X : CBlock S | ‖X‖ ≤ ‖Z‖} ∩ {X : CBlock S | Xᵀ * C = C * X}
  have hi : Continuous (fun X : CBlock S => X) := continuous_id
  have hs : IsClosed s :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_eq (hi.matrix_transpose.mul continuous_const) (continuous_const.mul hi))
  have hm : MapsTo (rootIteration Z) s s := fun X h =>
    ⟨rootIteration_bound _ _ hz h.1, rootIteration_charge hc h.2⟩
  let k : ℝ≥0 := ⟨‖Z‖, norm_nonneg _⟩
  have hk : ContractingWith k (hm.restrict _ s s) := by
    refine ⟨show ‖Z‖ < 1 from hz, LipschitzWith.of_dist_le_mul ?_⟩
    exact fun x y => rootIteration_contract Z x y x.prop.1 y.prop.1
  have h0 : (0 : CBlock S) ∈ s := by simp [s]
  obtain ⟨X,hX,hf,_⟩ :=
    ContractingWith.exists_fixedPoint' hs.isComplete hm hk h0 (edist_ne_top _ _)
  exact ⟨X,hX.1,hX.2,hf⟩

theorem charge_congruence_root {D C : CBlock S}
    (hd : ‖D - 1‖ < 1) (hc : Dᵀ * C = C * D) :
    ∃ R : CBlock S, R.det ≠ 0 ∧ R * R = D ∧ Rᵀ * C * R = C * D := by
  have h₀ : (D-1)ᵀ * C = C * (D-1) := by
    rw [transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one, hc]
  obtain ⟨X,hx,he,hf⟩ := charge_small_root hd h₀
  have hu : IsUnit (1 + X) := by
    have hi : ‖-X‖ < 1 := by rw [norm_neg]; exact hx.trans_lt hd
    simpa only [Units.val_oneSub, sub_neg_eq_add] using (Units.oneSub (-X) hi).isUnit
  have h₂ := congrArg (fun Y : CBlock S => (2 : ℝ) • Y) hf
  change (2 : ℝ) • (1/2 : ℝ) • (D - 1 - X * X) = (2 : ℝ) • X at h₂
  rw [smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul,
    show (2 : ℝ) • X = X + X by module] at h₂
  have hs : (1+X) * (1+X) = D := by
    rw [add_mul, one_mul, mul_add, mul_one]
    have h := (sub_eq_iff_eq_add.mp h₂)
    rw [sub_eq_iff_eq_add.mp h]
    abel
  refine ⟨1+X, isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu), hs, ?_⟩
  have hm : (1+X)ᵀ * C = C * (1+X) := by
    rw [transpose_add, transpose_one, add_mul, mul_add, one_mul, mul_one, he]
  rw [hm, mul_assoc, hs]

end XuGap

#print axioms XuGap.rootIteration_bound
#print axioms XuGap.rootIteration_contract
#print axioms XuGap.rootIteration_charge
#print axioms XuGap.charge_small_root
#print axioms XuGap.charge_congruence_root
