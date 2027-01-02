import TargetLocalWard.Equivalence

/-! A quantitative test. Every Hessian obeying the patch law is bounded by the single Wilson quadratic form in its two slots, with constant its original operator norm. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
open scoped Classical
variable {P : Set (Edge N)}
def residue (P : Set (Edge N)) (x : Frame N) : Frame N :=
  fun a e => if he : e ∈ P then (circuit he).period (x a) else 0

theorem residue_exact (P : Set (Edge N)) (x : Frame N) :
    OnGradient P (x - residue P x) := by
  intro a
  refine ⟨potential P (x a), fun e he => ?_⟩
  simp only [Pi.sub_apply,residue,dif_pos he,circuit_eval,sub_sub_cancel]

theorem member_bound {A B : Type*} [Fintype A] [Fintype B]
    (F : A → B → ℝ) (a : A) (b : B) :
    (F a b) ^ 2 ≤ ∑ i, ∑ j, (F i j) ^ 2 := by
  have h : (F a b) ^ 2 ≤ ∑ j, (F a j) ^ 2 :=
    Finset.single_le_sum (f:=fun j => (F a j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  exact h.trans (Finset.single_le_sum (f:=fun i => ∑ j, (F i j)^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))

theorem residue_bound (P : Set (Edge N)) (x : Frame N) :
    ‖residue P x‖ ≤ Real.sqrt (hess (readField (ordered N) (detector P)) x x) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun e => ?_
  by_cases he : e ∈ P
  · rw [residue,dif_pos he,Real.norm_eq_abs,← Real.sqrt_sq_eq_abs,detects_all]
    apply Real.sqrt_le_sqrt
    exact member_bound (fun i (j : P) => (circuit j.property).period (x i)) a ⟨e,he⟩
  · simp only [residue,dif_neg he,norm_zero]
    exact Real.sqrt_nonneg _

theorem dominated {ρ : Chart N} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : GaugeField N → Y} (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    (x y : Frame N) :
    ‖hess (readField ρ f) x y‖ ≤ ‖hess (readField ρ f)‖ *
      Real.sqrt (hess (readField (ordered N) (detector P)) x x) *
      Real.sqrt (hess (readField (ordered N) (detector P)) y y) := by
  have g := after_removal h hd x y (residue_exact P x) (residue_exact P y)
  rw [sub_sub_cancel,sub_sub_cancel] at g
  exact g.trans (mul_le_mul (mul_le_mul_of_nonneg_left (residue_bound P x) (norm_nonneg (hess (readField ρ f))))
    (residue_bound P y) (norm_nonneg (residue P y))
    (mul_nonneg (norm_nonneg (hess (readField ρ f))) (Real.sqrt_nonneg _)))

end
end TargetLocalWard

#print axioms TargetLocalWard.residue
#print axioms TargetLocalWard.residue_exact
#print axioms TargetLocalWard.member_bound
#print axioms TargetLocalWard.residue_bound
#print axioms TargetLocalWard.dominated
