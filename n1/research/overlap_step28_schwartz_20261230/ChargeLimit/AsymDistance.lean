import ChargeLimit.AsymPhase

/-! Unnormalized squared chord controls the group metric and all real coordinate components. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

omit [Fintype E] in
lemma chord_eq (x : Links E) (e : E) : dist (x e) (1:SU2) = Force.chord (x e) := by
  change dist (x e).val (1:Tree.Mat) = _
  rw [dist_eq_norm]
  rfl

lemma metric_bound (x : Links E) : dist x 1 ^ 2 ≤ Gibbs.distSq x 1 := by
  apply (Real.le_sqrt dist_nonneg (Gibbs.dist_nonneg x 1)).mp
  refine (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr fun e => ?_
  change dist (x e).val (1:Tree.Mat) ≤ _
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg ((x e).val-1))]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f:=fun i => ‖(x i).val - ((1:Links E) i).val‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ e)

theorem read_bound : ∃ b J : ℝ, 0 < b ∧ 0 < J ∧ ∀ {E : Type} [Fintype E] (x : Links E),
    dist x 1 ≤ b → size (get x) ≤ J * Gibbs.distSq x 1 := by
  obtain ⟨R⟩ := Chart.Coordinates.patch (show (0:ℝ) < 1 by norm_num)
  have hp := R.large
  refine ⟨R.width/2,3*R.C^2,half_pos R.pos,by positivity,?_⟩
  intro E _ x hx
  rw [size,Gibbs.distSq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have ht : Force.chord (x e) < R.width := by
    rw [← chord_eq]
    exact (dist_le_pi_dist x 1 e).trans_lt (hx.trans_lt (half_lt_self R.pos))
  have he (i : Fin 3) : (get x e i)^2 ≤ (R.C * Force.chord (x e))^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (get x e) i).trans (R.read _ ht).2.2
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow] at h
  simpa only [Nat.cast_ofNat,← mul_assoc,Force.chord,Pi.one_apply] using! h

end ChargeLimit.Asymptotic
