import ChargeLimit.Tests

/-! Spatial dilations leave time untouched. All bounds use the literal
R+1 from the article, including the R = 0 test. -/
noncomputable section
open scoped ContDiff
namespace ChargeLimit

private def scaleLinear (n : ℕ) : X →ₗ[ℝ] X where
  toFun x := WithLp.toLp 2 (fun i => if i = 3 then x i else x i / length n)
  map_add' x y := by ext i; simp [add_div]; split <;> simp
  map_smul' a x := by ext i; simp [mul_div_assoc]

private theorem scale_norm_le (n : ℕ) (x : X) : ‖scaleLinear n x‖ ≤ ‖x‖ := by
  suffices h : ‖scaleLinear n x‖^2 ≤ ‖x‖^2 by nlinarith [norm_nonneg x]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖if i = 3 then x i else x i / length n‖ ≤ _
  split
  · exact le_rfl
  · rw [norm_div, Real.norm_eq_abs (length n), abs_of_pos (length_pos n)]
    exact div_le_self (norm_nonneg _) (length_one n)

def rescale (n : ℕ) : X →L[ℝ] X :=
  (scaleLinear n).mkContinuous 1 fun x => by simpa using scale_norm_le n x

theorem rescale_apply (n : ℕ) (x : X) (i : Fin 4) :
    rescale n x i = if i = 3 then x i else x i / length n := rfl

theorem rescale_inverse_bound (n : ℕ) (x : X) : ‖x‖ ≤ length n * ‖rescale n x‖ := by
  have := length_pos n
  suffices h : ‖x‖^2 ≤ (length n * ‖rescale n x‖)^2 by
    nlinarith [mul_nonneg this.le (norm_nonneg (rescale n x))]
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow, rescale_apply]
  apply pow_le_pow_left₀ (norm_nonneg _)
  split
  · exact le_mul_of_one_le_left (norm_nonneg _) (length_one n)
  · rw [norm_div, Real.norm_eq_abs (length n), abs_of_pos this, mul_div_cancel₀ _ this.ne']

def Rescaled (h : ℕ → Test) : Prop := ∀ n x, h n x = h 0 (rescale n x)

/-- At most the weight order is lost, independently of the derivative order. -/
theorem Rescaled.cost {h : ℕ → Test} (hh : Rescaled h) (i j n : ℕ) :
    jet i j (h n) ≤ jet i j (h 0) * length n ^ i := by
  have hL := length_pos n
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg (apply_nonneg _ _) (pow_nonneg hL.le _))
  intro x
  have he : ⇑(h n) = ⇑(h 0) ∘ rescale n := funext (hh n)
  have hn : ‖rescale n‖ ≤ 1 := (rescale n).opNorm_le_bound zero_le_one
    fun y => by rw [one_mul]; exact scale_norm_le _ _
  have hd : ‖iteratedFDeriv ℝ j (h n) x‖ ≤ ‖iteratedFDeriv ℝ j (h 0) (rescale n x)‖ := by
    rw [he, (rescale n).iteratedFDeriv_comp_right ((h 0).smooth ⊤) x (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hn)
  calc
    _ ≤ (length n * ‖rescale n x‖) ^ i * ‖iteratedFDeriv ℝ j (h 0) (rescale n x)‖ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (rescale_inverse_bound n x) _) hd
        (norm_nonneg _) (by positivity)
    _ = (‖rescale n x‖ ^ i * ‖iteratedFDeriv ℝ j (h 0) (rescale n x)‖) *
          length n ^ i := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((h 0).le_seminorm ℂ _ _ _) (pow_nonneg hL.le _)

def TestGrowth (u : ℕ → Test) : Prop := ∀ i j, Growth fun n => jet i j (u n)
def TestRapid (u : ℕ → Test) : Prop := ∀ i j, Rapid fun n => jet i j (u n)

lemma Rescaled.grows {h : ℕ → Test} (hh : Rescaled h) : TestGrowth h :=
  fun i j => ⟨i,jet i j (h 0),apply_nonneg _ _,hh.cost i j⟩

lemma TestGrowth.next {h : ℕ → Test} (hh : TestGrowth h) : TestGrowth fun n => h (n+1) :=
  fun i j => (hh i j).next

lemma TestGrowth.const (f : Test) : TestGrowth fun _ => f := fun _ _ => Growth.const _

lemma TestGrowth.cut (f : Test) : TestGrowth fun n => ChargeLimit.cut n f := by
  intro i j
  obtain ⟨C,_,h⟩ := cut_bounded i j f
  exact (Growth.const C).mono h

lemma TestRapid.cut (f : Test) : TestRapid fun n => ChargeLimit.cut n f - f :=
  fun i j => cut_rapid i j f

end ChargeLimit
