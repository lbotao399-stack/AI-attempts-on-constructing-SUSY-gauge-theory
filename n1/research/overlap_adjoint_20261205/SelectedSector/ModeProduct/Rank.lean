import ModeProduct.Optimal

/-! Select any k smallest modes with multiplicities. The bound is independent of the choice at a tied eigenvalue. -/
namespace XuGap.ModeProduct
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open PowerTrace (along det_along norm_along)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : Matrix ι ι ℂ)
local notation "L" => star A * A
variable (k : ℕ)
local notation "v" => fun i => weight (spectrum A i)

theorem select (h : k ≤ Fintype.card ι) :
    ∃ (s : Finset ι) (t : ℝ), s.card = k ∧ 0 ≤ t ∧
      (∀ i ∈ s, v i ≤ t) ∧ ∀ i ∈ sᶜ, t ≤ v i := by
  induction k with
  | zero => exact ⟨∅,0,rfl,le_rfl,by simp,fun _ _ => Real.sqrt_nonneg _⟩
  | succ k ih =>
    obtain ⟨s,t,a,b,c,d⟩ := ih (Nat.le_of_succ_le h)
    have u : (sᶜ : Finset ι).Nonempty := by
      rw [← Finset.card_pos,Finset.card_compl,a]
      omega
    obtain ⟨i,e,f⟩ := Finset.exists_min_image sᶜ v u
    refine ⟨insert i s,v i,?_,Real.sqrt_nonneg _,?_,?_⟩
    · rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp e),a]
    · intro l q
      rcases Finset.mem_insert.mp q with rfl|q
      · exact le_rfl
      exact (c l q).trans (d i e)
    · intro l q
      exact f l (Finset.mem_compl.mpr fun hl =>
        Finset.mem_compl.mp q (Finset.mem_insert_of_mem hl))

theorem retain (s : Finset ι) :
    (∏ i ∈ sᶜ, v i) ≤ leading A s.card := by
  rw [characterization]
  intro r hr
  rw [product,← Finset.prod_compl_mul_prod s]
  refine mul_le_mul ?_ ?_ (pow_nonneg hr.le _)
    (Finset.prod_nonneg fun i _ => (positive r hr _).le)
  · exact Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => le_max_right _ _)
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hr.le) (fun _ _ => le_max_left _ _)

theorem saturate (s : Finset ι) (r : ℝ) (a : ∀ i ∈ s, v i ≤ r) :
    product A r = (∏ i ∈ sᶜ, capped r (spectrum A i)) * r^s.card := by
  rw [product,← Finset.prod_compl_mul_prod s,← Finset.prod_const]
  congr 1
  exact Finset.prod_congr rfl (fun i hi => max_eq_left (a i hi))

open Filter Topology

theorem exact_product (s : Finset ι) (t : ℝ) (b : 0 ≤ t)
    (c : ∀ i ∈ s, v i ≤ t) (d : ∀ i ∈ sᶜ, t ≤ v i) :
    leading A s.card = ∏ i ∈ sᶜ, v i := by
  apply le_antisymm _ (retain A s)
  have h : Continuous (fun r : ℝ => ∏ i ∈ sᶜ, capped (max r t) (spectrum A i)) := by
    unfold capped
    fun_prop
  have z := h.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)
  have a : (∏ i ∈ sᶜ, capped (max 0 t) (spectrum A i)) = ∏ i ∈ sᶜ, v i := by
    rw [max_eq_right b]
    exact Finset.prod_congr rfl (fun i hi => max_eq_right (d i hi))
  rw [← a]
  refine ge_of_tendsto z ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have e : 0 < max r t := lt_of_lt_of_le hr (le_max_left _ _)
  have u := optimal A s.card (max r t) e
  rwa [saturate A s _ (fun i hi => (c i hi).trans (le_max_right _ _)),
    mul_div_cancel_right₀ _ (pow_pos e _).ne'] at u

end

/-! The optimized factor is the product of the largest square roots of singular values. More null modes than unrestricted slots force that product to vanish. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open PowerTrace (along det_along norm_along)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : Matrix ι ι ℂ)
local notation "L" => star A * A
variable (k : ℕ)
local notation "v" => fun i => weight (spectrum A i)

theorem largest (h : k ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = k ∧ (∀ i ∈ s, ∀ l ∈ sᶜ, v i ≤ v l) ∧
      leading A k = ∏ i ∈ sᶜ, v i := by
  obtain ⟨s,t,a,b,c,d⟩ := select A k h
  exact ⟨s,a,fun i e l f => (c i e).trans (d l f),
    by rw [← a,exact_product A s t b c d]⟩

theorem leading_zero : leading A 0 = product A 0 := by
  have a := exact_product A ∅ 0 le_rfl (by simp) (fun _ _ => Real.sqrt_nonneg _)
  simpa [product,capped,weight,Finset.prod_congr] using a

theorem full : leading A (Fintype.card ι) = 1 := by
  obtain ⟨s,a,_,e⟩ := largest A (Fintype.card ι) le_rfl
  have d := Finset.eq_univ_of_card s a
  simpa [d] using e

theorem vanish (h : k < (Finset.univ.filter (fun i => spectrum A i = 0)).card) :
    leading A k = 0 := by
  have t : k ≤ Fintype.card ι := h.le.trans (Finset.card_le_univ _)
  obtain ⟨s,a,_,e⟩ := largest A k t
  by_contra z
  have r : Finset.univ.filter (fun i => spectrum A i = 0) ⊆ s := by
    intro i w
    by_contra f
    exact z (e.trans (Finset.prod_eq_zero (Finset.mem_compl.mpr f)
      (by simp [weight,(Finset.mem_filter.mp w).2])))
  exact (not_le.mpr h) ((Finset.card_le_card r).trans_eq a)

end

end
end XuGap.ModeProduct
#print axioms XuGap.ModeProduct.select
#print axioms XuGap.ModeProduct.retain
#print axioms XuGap.ModeProduct.saturate
#print axioms XuGap.ModeProduct.exact_product
#print axioms XuGap.ModeProduct.largest
#print axioms XuGap.ModeProduct.leading_zero
#print axioms XuGap.ModeProduct.full
#print axioms XuGap.ModeProduct.vanish
