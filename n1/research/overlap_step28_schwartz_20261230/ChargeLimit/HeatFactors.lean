import ChargeLimit.HeatSpacetime

/-! Factor independent integrations in a noncommutative product.
All Schwartz profiles are allowed, without support restrictions. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

variable {k : ℕ} {r : ℝ}

def factors (M : Fin k → EndOp E) := (List.ofFn M).prod

lemma factors_cons (M : Fin (k+1) → EndOp E) :
    factors M = M 0 * factors (fun i => M i.succ) := by
  rw [factors,List.ofFn_succ,List.prod_cons]
  rfl

lemma factors_scalar (c : Fin k → ℂ) (M : Fin k → EndOp E) :
    factors (fun i => c i • M i) = (∏ i, c i) • factors M := by
  induction k with
  | zero => simp [factors]
  | succ k ih =>
    rw [factors_cons,factors_cons,Fin.prod_univ_succ,ih (fun i => c i.succ) (fun i => M i.succ),
      smul_mul_assoc,mul_smul_comm,smul_smul]

lemma factors_step {f : X → EndOp E} {g : Points n → EndOp E}
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x : Points (n+1) => f (x 0) * g (fun i => x i.succ)) ∧
    (∫ x : Points (n+1), f (x 0) * g (fun i => x i.succ)) = (∫ a, f a) * (∫ x, g x) := by
  let m := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
  have hm : MeasurePreserving m volume volume := volume_preserving_piFinSuccAbove _ _
  let H (q : X × Points n) := f q.1 * g q.2
  have he : (fun x : Points (n+1) => f (x 0) * g (fun i => x i.succ)) = H ∘ m := by
    funext x
    change _ = f (x 0) * g (fun i => x ((0 : Fin (n+1)).succAbove i))
    rw [Fin.succAbove_zero]
  have hi : Integrable H (volume.prod volume) := hf.mul_prod hg
  rw [he]
  refine ⟨(hm.integrable_comp_emb m.measurableEmbedding).mpr hi,?_⟩
  refine (hm.integral_comp m.measurableEmbedding H).trans ((integral_prod H hi).trans ?_)
  simp only [H,integral_const_mul_of_integrable hg,integral_mul_const_of_integrable hf]

theorem factors_integral [CompleteSpace E] (f : Fin k → X → EndOp E)
    (hi : ∀ i, Integrable (f i)) :
    Integrable (fun x : Points k => factors (fun i => f i (x i))) ∧
    (∫ x : Points k, factors (fun i => f i (x i))) = factors (fun i => ∫ a, f i a) := by
  induction k with
  | zero =>
    simp only [Measure.volume_pi_eq_dirac (α:=fun _ : Fin 0 => X) 0,integral_dirac,
      factors,List.ofFn_zero,List.prod_nil]
    exact ⟨integrable_const _,True.intro⟩
  | succ k ih =>
    obtain ⟨hu,he⟩ := ih (fun i => f i.succ) (fun i => hi i.succ)
    have h := factors_step (hi 0) hu
    rw [he] at h
    simp only [factors_cons]
    exact h

namespace Smeared
variable (A : Smeared K)

def regular (r : ℝ) (f : Test) := ∫ x, f x • A.lifted r x

lemma regular_integrable (hr : 0 < r) (f : Test) :
    Integrable fun x => f x • A.lifted r x := by
  refine (f.integrable.norm.mul_const ‖A.point (r/2)‖).mono'
    (f.continuous.smul (A.lifted_cont hr)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (A.lifted_norm hr x) (norm_nonneg _)

end Smeared
end ChargeLimit.Heat
