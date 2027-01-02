import HiddenPenalty

/-! # Stability of the effective one-link integral in the sixth-power norm -/
namespace Paper.Occupied
open MeasureTheory
noncomputable section
variable {ι : Type*}

/-- The six functions may be different and need not be independent. -/
theorem six_integral_le_one (s : Finset ι) (hs : s.card = 6) (u : ι → SU2 → ℝ)
    (hm : ∀ i ∈ s, Measurable (u i)) (hn : ∀ i ∈ s, ∀ g, 0 ≤ u i g)
    (hi : ∀ i ∈ s, Integrable (fun g => u i g ^ 6) haar)
    (hb : ∀ i ∈ s, (∫ g, u i g ^ 6 ∂haar) ≤ 1) :
    Integrable (fun g => ∏ i ∈ s, u i g) haar ∧ (∫ g, (∏ i ∈ s, u i g) ∂haar) ≤ 1 := by
  have h (g) : (∏ i ∈ s, u i g) ≤ (∑ i ∈ s, u i g ^ 6) / 6 :=
    six_mean s hs (fun i => u i g) (fun i hp => hn i hp g)
  have hI := (integrable_finsetSum s hi).div_const 6
  have hF : Integrable (fun g => ∏ i ∈ s, u i g) haar := by
    refine hI.mono' (Finset.measurable_prod s hm).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i hp => hn i hp g)]
    exact h g
  refine ⟨hF, (integral_mono hF hI h).trans ?_⟩
  rw [integral_div,integral_finsetSum s hi]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hb) (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  norm_num [hs]

theorem six_integral_change (s : Finset ι) (hs : s.card = 6)
    (u v : ι → SU2 → ℝ)
    (hu : ∀ i ∈ s, Measurable (u i) ∧ (∀ g, 0 ≤ u i g) ∧
      Integrable (fun g => u i g ^ 6) haar ∧ (∫ g, u i g ^ 6 ∂haar) ≤ 1)
    (hv : ∀ i ∈ s, Measurable (v i) ∧ (∀ g, 0 ≤ v i g) ∧
      Integrable (fun g => v i g ^ 6) haar ∧ (∫ g, v i g ^ 6 ∂haar) ≤ 1)
    {d : ℝ} (hd : 0 < d)
    (he : ∀ i ∈ s, Integrable (fun g => (|u i g - v i g| / d)^6) haar ∧
      (∫ g, (|u i g - v i g| / d)^6 ∂haar) ≤ 1) :
    |(∫ g, (∏ i ∈ s, u i g) ∂haar) - (∫ g, (∏ i ∈ s, v i g) ∂haar)| ≤ 6*d := by
  classical
  let f (t : Finset ι) (i : ι) := if i ∈ t then u i else v i
  let Z (t : Finset ι) (g : SU2) := ∏ i ∈ s, f t i g
  have hf (t : Finset ι) (i) (hi : i ∈ s) :
      Measurable (f t i) ∧ (∀ g, 0 ≤ f t i g) ∧ Integrable (fun g => f t i g ^ 6) haar ∧
      (∫ g, f t i g ^ 6 ∂haar) ≤ 1 := by
    unfold f
    split
    · exact hu i hi
    · exact hv i hi
  have hi (t) : Integrable (Z t) haar :=
    (six_integral_le_one s hs (f t) (fun i h => (hf t i h).1) (fun i h => (hf t i h).2.1)
      (fun i h => (hf t i h).2.2.1) (fun i h => (hf t i h).2.2.2)).1
  have hstep (t : Finset ι) (p : ι) (hp : p ∈ s) (ht : p ∉ t) :
      |(∫ g, Z (insert p t) g ∂haar) - (∫ g, Z t g ∂haar)| ≤ d := by
    let a (i : ι) := if i = p then (fun g => |u i g - v i g| / d) else f t i
    have ha (i) (h : i ∈ s) :
        Measurable (a i) ∧ (∀ g, 0 ≤ a i g) ∧ Integrable (fun g => a i g ^ 6) haar ∧
          (∫ g, a i g ^ 6 ∂haar) ≤ 1 := by
      unfold a
      split
      · refine ⟨?_,fun _ => by positivity,he i h⟩
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using (((hu i h).1.sub (hv i h).1).norm.div_const d)
      · exact hf t i h
    have hh := six_integral_le_one s hs a (fun i h => (ha i h).1) (fun i h => (ha i h).2.1)
      (fun i h => (ha i h).2.2.1) (fun i h => (ha i h).2.2.2)
    have eq (g) : ‖Z (insert p t) g - Z t g‖ = d * ∏ i ∈ s, a i g := by
      have h₁ : (∏ i ∈ s.erase p, f (insert p t) i g) = ∏ i ∈ s.erase p, f t i g := by
        refine Finset.prod_congr rfl fun i h => ?_
        simp [f,(Finset.mem_erase.mp h).1]
      have h₂ : (∏ i ∈ s.erase p, a i g) = ∏ i ∈ s.erase p, f t i g := by
        refine Finset.prod_congr rfl fun i h => ?_
        simp only [a,if_neg (Finset.mem_erase.mp h).1]
      have h₃ : 0 ≤ ∏ i ∈ s.erase p, f t i g :=
        Finset.prod_nonneg fun i h => (hf t i (Finset.mem_erase.mp h).2).2.1 g
      unfold Z
      rw [← Finset.mul_prod_erase s (fun i => f (insert p t) i g) hp,
        ← Finset.mul_prod_erase s (fun i => f t i g) hp,
        ← Finset.mul_prod_erase s (fun i => a i g) hp,h₁,h₂,← sub_mul,norm_mul,
        Real.norm_of_nonneg h₃,Real.norm_eq_abs,← mul_assoc d]
      simp only [a,if_true,f,Finset.mem_insert_self,if_neg ht,mul_div_cancel₀ _ hd.ne']
    rw [← integral_sub (hi _) (hi _),← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [eq]
    rw [integral_const_mul]
    exact mul_le_of_le_one_right hd.le hh.2
  have hbound (t : Finset ι) (ht : t ⊆ s) :
      |(∫ g, Z t g ∂haar) - (∫ g, Z ∅ g ∂haar)| ≤ (t.card : ℝ) * d := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t hp ih =>
      have h := hstep t p (ht (Finset.mem_insert_self ..)) hp
      have h' := ih (Finset.subset_insert _ _ |>.trans ht)
      rw [Finset.card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp h,abs_le.mp h']
  have h0 : Z ∅ = fun g => ∏ i ∈ s, v i g := by funext g; simp [Z,f]
  have h1 : Z s = fun g => ∏ i ∈ s, u i g := by
    funext g
    exact Finset.prod_congr rfl fun i hi => by simp only [f,if_pos hi]
  have h := hbound s (Finset.Subset.refl _)
  rw [h0,h1,hs] at h
  exact_mod_cast h

end
end Paper.Occupied
