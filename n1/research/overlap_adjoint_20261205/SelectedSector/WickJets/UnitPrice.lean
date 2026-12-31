import WickJets.Curry
import RetainedPaths.Suprema

/-! Estimate each real multilinear operator on its own closed product of unit balls. The summed budget allows a different input vector for every output. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {A B P Q : ℝ}

variable {n : ℕ} {Y : Type} [Fintype Y]

abbrev balls (n : ℕ) (F : Type) [NormedAddCommGroup F] :=
  {v : Fin n → F // ∀ i, ‖v i‖ ≤ 1}

theorem rescale (T : MultilinearMap ℝ (fun _ : Fin n => F) G)
    (h : ∀ v : balls n F, ‖T v.val‖ ≤ P) (m : Fin n → F) :
    ‖T m‖ ≤ P * ∏ i, ‖m i‖ := by
  let u := fun i => ‖m i‖⁻¹ • m i
  have b (i) : ‖u i‖ ≤ 1 := by
    by_cases he : m i = 0
    · simp [u,he]
    · simp [u,norm_smul,norm_ne_zero_iff.mpr he]
  have eq : (fun i => ‖m i‖ • u i) = m := by
    funext i
    by_cases he : m i = 0
    · simp [u,he]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr he) _
  have e := T.map_smul_univ (fun i => ‖m i‖) u
  rw [eq] at e
  have hn : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn,mul_comm]
  exact mul_le_mul_of_nonneg_right (h ⟨u,b⟩) hn

theorem operator_price (T : Y → MultilinearMap ℝ (fun _ : Fin n => F) G) (hp : 0 ≤ P)
    (h : ∀ v : Y → balls n F, ∑ y, ‖T y (v y).val‖ ≤ P) :
    ∃ L : Y → F [×n]→L[ℝ] G, (∀ y m, L y m = T y m) ∧ ∑ y, ‖L y‖ ≤ P := by
  let p := fun y (v : balls n F) => ‖T y v.val‖
  have total := RetainedPaths.sum_sup p (fun _ _ => norm_nonneg _) _ hp h
  have ok (y) (v : balls n F) : ‖T y v.val‖ ≤ ⨆ w, p y w := by
    refine le_ciSup (f := p y) ⟨P,?_⟩ v
    rintro _ ⟨w,rfl⟩
    exact (Finset.single_le_sum (f := fun z => p z w)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ y)).trans (h (fun _ => w))
  refine ⟨fun y => (T y).mkContinuous _ (rescale (T y) (ok y)),fun _ _ => rfl,?_⟩
  exact (Finset.sum_le_sum fun y _ =>
    (T y).mkContinuous_norm_le (Real.iSup_nonneg fun _ => norm_nonneg _)
      (rescale (T y) (ok y))).trans total

end
end XuGap.WickJets
#print axioms XuGap.WickJets.balls
#print axioms XuGap.WickJets.rescale
#print axioms XuGap.WickJets.operator_price
