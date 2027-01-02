import LocalRows.Array
import FrozenLog.Transfer

/-! A bounded real linear combination multiplies the base cost and the direction scale by its total absolute weight. Probability weights cost one. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

theorem Jet.linear (p : Jet N x t D A f) (L : Y →L[ℝ] Z)
    (h : 1 ≤ B) (b : ∀ y, ‖L y‖ ≤ B * ‖y‖) :
    Jet N x t D (B*A) (L ∘ f) := by
  refine ⟨one_le_mul_of_one_le_of_one_le h p.pos,
    (b _).trans (mul_le_mul_of_nonneg_left p.base (zero_le_one.trans h)),?_⟩
  rw [mul_assoc]
  exact FrozenLog.transfer p.motion L h b

theorem Jet.contract (p : Jet N x t D A f) (L : Y →L[ℝ] Z) (b : ∀ y, ‖L y‖ ≤ ‖y‖) :
    Jet N x t D A (L ∘ f) := by
  have v := p.linear L (le_refl 1) (fun y => by rw [one_mul]; exact b y)
  rwa [one_mul] at v

theorem Jet.fst {f : E → Y × Z} (p : Jet N x t D A f) :
    Jet N x t D A (fun y => (f y).1) :=
  p.contract (ContinuousLinearMap.fst ℝ Y Z) (fun _ => norm_fst_le _)

theorem Jet.snd {f : E → Y × Z} (p : Jet N x t D A f) :
    Jet N x t D A (fun y => (f y).2) :=
  p.contract (ContinuousLinearMap.snd ℝ Y Z) (fun _ => norm_snd_le _)

variable {I : Type} [Fintype I]

def total (w : I → ℝ) : (I → Y) →L[ℝ] Y :=
  ∑ i, w i • ContinuousLinearMap.proj i

theorem total_apply (w : I → ℝ) (y : I → Y) :
    total w y = ∑ i, w i • y i := by simp [total]

include ht hd in
theorem combine (w : I → ℝ) (h : 1 ≤ B) (b : ∑ i, |w i| ≤ B)
    (v : I → E → Y) (a : 1 ≤ A) (p : ∀ i, Jet N x t D A (v i)) :
    Jet N x t D (B*A) (fun y => ∑ i, w i • v i y) := by
  have m := array ht hd (fun y i => v i y) a p
  have k (z : I → Y) : ‖total w z‖ ≤ B*‖z‖ := by
    rw [total_apply]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right b (norm_nonneg z)))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg _)
  simpa only [Function.comp_def,total_apply] using m.linear (total w) h k

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.Jet.linear
#print axioms XuGap.LocalRows.Jet.contract
#print axioms XuGap.LocalRows.Jet.fst
#print axioms XuGap.LocalRows.Jet.snd
#print axioms XuGap.LocalRows.total
#print axioms XuGap.LocalRows.total_apply
#print axioms XuGap.LocalRows.combine
