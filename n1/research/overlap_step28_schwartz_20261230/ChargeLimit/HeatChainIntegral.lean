import ChargeLimit.HeatCoordinates

/-! Fubini for noncommuting products along a heat-separated time
list. All intermediate integrals are in the operator norm. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

lemma spatial_prod {f : Three → EndOp E} {g : Places n → EndOp E}
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x : Places (n+1) => f (x 0) * g (fun i => x i.succ)) ∧
    (∫ x : Places (n+1), f (x 0) * g (fun i => x i.succ)) = (∫ a, f a) * (∫ x, g x) := by
  let m := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Three) 0
  have hm : MeasurePreserving m volume volume := volume_preserving_piFinSuccAbove _ _
  let H (q : Three × Places n) := f q.1 * g q.2
  have he : (fun x : Places (n+1) => f (x 0) * g (fun i => x i.succ)) = H ∘ m := by
    funext x
    change _ = f (x 0) * g (fun i => x ((0 : Fin (n+1)).succAbove i))
    rw [Fin.succAbove_zero]
  have hi : Integrable H (volume.prod volume) := hf.mul_prod hg
  rw [he]
  refine ⟨(hm.integrable_comp_emb m.measurableEmbedding).mpr hi,?_⟩
  refine (hm.integral_comp m.measurableEmbedding H).trans ((integral_prod H hi).trans ?_)
  simp only [H,integral_const_mul_of_integrable hg,integral_mul_const_of_integrable hf]

def timed (K : Flow E) (e : ℝ) : {n : ℕ} → Times (n+1) → (Fin (n+1) → EndOp E) → EndOp E
  | 0, _, M => M 0
  | _+1, t, M => M 0 * K.act (tick (t 0 - t (Fin.succ 0) - (e+e))) *
      timed K e (fun i => t i.succ) (fun i => M i.succ)

theorem timed_integral (K : Flow E) (e : ℝ) (t : Times (n+1)) (f : Fin (n+1) → Three → EndOp E)
    (hi : ∀ i, Integrable (f i)) :
    Integrable (fun x : Places (n+1) => timed K e t (fun i => f i (x i))) ∧
    (∫ x : Places (n+1), timed K e t (fun i => f i (x i))) =
      timed K e t (fun i => ∫ a, f i a) := by
  induction n with
  | zero =>
    let m := MeasurableEquiv.funUnique (Fin 1) Three
    have hm : MeasurePreserving m volume volume := volume_preserving_funUnique _ _
    exact ⟨(hm.integrable_comp_emb m.measurableEmbedding).mpr (hi 0),
      hm.integral_comp m.measurableEmbedding (f 0)⟩
  | succ n ih =>
    let D := K.act (tick (t 0 - t (Fin.succ 0) - (e+e)))
    obtain ⟨hu,he⟩ := ih (fun i => t i.succ) (fun i => f i.succ) (fun i => hi i.succ)
    have h := spatial_prod ((hi 0).mul_const D) hu
    rw [he,integral_mul_const_of_integrable (hi 0)] at h
    exact h

lemma timed_scalar (K : Flow E) (e : ℝ) (t : Times (n+1)) (c : Fin (n+1) → ℂ)
    (M : Fin (n+1) → EndOp E) :
    timed K e t (fun i => c i • M i) = (∏ i, c i) • timed K e t M := by
  induction n with
  | zero => simp [timed]
  | succ n ih =>
    rw [timed,timed,Fin.prod_univ_succ,ih (fun i => t i.succ) (fun i => c i.succ)
      (fun i => M i.succ),smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul]

end ChargeLimit.Heat
