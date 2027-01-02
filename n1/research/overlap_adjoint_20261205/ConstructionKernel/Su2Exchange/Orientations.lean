import Su2Exchange.Telescoping

/-! Minimum over every orientation, including zero factors and forbidden hybrids. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {X : E → Finset I} {D L K : Finset E}
    {b : E → Mask I → ℝ} {e : E}

def Depends (X : E → Finset I) (b : E → Mask I → ℝ) : Prop :=
  ∀ e a c, (∀ i ∈ X e, a i = c i) → b e a = b e c

def doubled (b : E → Mask I → ℝ) (e : E) (a : Mask I) :=
  b e a * b e (toggle univ a)

def least (b : E → Mask I → ℝ) (e : E) :=
  univ.inf' univ_nonempty (doubled b e)

def opened (b : E → Mask I → ℝ) (e : E) (a : Mask I) :=
  doubled b e a - least b e

theorem least_bound (b : E → Mask I → ℝ) (e : E) (a : Mask I) :
    least b e ≤ doubled b e a :=
  Finset.inf'_le _ (mem_univ _)

theorem least_nonneg (h : ∀ e a, 0 ≤ b e a) (e : E) : 0 ≤ least b e :=
  Finset.le_inf' _ _ fun _ _ => mul_nonneg (h _ _) (h _ _)

theorem opened_nonneg (b : E → Mask I → ℝ) (e : E) (a : Mask I) :
    0 ≤ opened b e a := sub_nonneg.mpr (least_bound b e a)

theorem doubled_invariant (h : Depends X b) {S : Finset I} (hs : Closed X L S)
    (he : e ∈ L) (a : Mask I) : doubled b e (toggle S a) = doubled b e a := by
  unfold doubled
  rw [toggle_comm univ S]
  by_cases h0 : ∃ i ∈ X e, i ∈ S
  · obtain ⟨i,hi,hS⟩ := h0
    have h1 (c : Mask I) : b e (toggle S c) = b e (toggle univ c) := by
      apply h
      intro j hj
      simp [toggle,hs e he i hi j hj hS]
    rw [h1,h1 (toggle univ a),toggle_twice,mul_comm]
  push_neg at h0
  have h1 (c : Mask I) : b e (toggle S c) = b e c := by
    apply h
    intro j hj
    simp [toggle,h0 j hj]
  rw [h1,h1]

theorem opened_zero (h : ∃ a, doubled b e a = 0) (hp : ∀ e a, 0 ≤ b e a) (a : Mask I) :
    opened b e a = doubled b e a := by
  obtain ⟨c,hc⟩ := h
  have hh : least b e = 0 := le_antisymm ((least_bound b e c).trans_eq hc) (least_nonneg hp e)
  simp [opened,hh]

theorem opened_bound {v : ℝ} (h : ∀ a, Real.exp (-v) ≤ b e a ∧ b e a ≤ Real.exp v)
    (a : Mask I) : opened b e a ≤ 4 * v * doubled b e a := by
  have h1 : Real.exp (-v + -v) ≤ least b e := by
    apply Finset.le_inf'
    intro c _
    rw [Real.exp_add]
    exact mul_le_mul (h _).1 (h _).1 (Real.exp_pos _).le ((Real.exp_pos _).le.trans (h _).1)
  have h2 : doubled b e a ≤ Real.exp (v + v) := by
    rw [Real.exp_add]
    exact mul_le_mul (h _).2 (h _).2 ((Real.exp_pos _).le.trans (h _).1) (Real.exp_pos _).le
  have hp : 0 ≤ doubled b e a := mul_nonneg
    ((Real.exp_pos _).le.trans (h _).1) ((Real.exp_pos _).le.trans (h _).1)
  have h3 : (-(4*v)+1) * doubled b e a ≤ least b e := by
    apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hp).trans
    apply (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans
    rw [← Real.exp_add,show -(4*v)+(v+v) = -v + -v by ring]
    exact h1
  unfold opened
  linarith

end XuGap.Su2Construction.Exchange
end

/-! Every prescribed set of open labels, with the original normalization throughout. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {X : E → Finset I} {D L K : Finset E}
    {b : E → Mask I → ℝ} {e : E}

variable [DecidableEq E]

def mass (b : E → Mask I → ℝ) (D : Finset E) (a : Mask I) :=
  ∏ e ∈ D, doubled b e a

def label (b : E → Mask I → ℝ) (D L : Finset E) (a : Mask I) :=
  (∏ e ∈ L, opened b e a) * (∏ e ∈ D \ L, least b e)

theorem label_pos (hp : ∀ e a, 0 ≤ b e a) (D L : Finset E) (a : Mask I) :
    0 ≤ label b D L a :=
  mul_nonneg (prod_nonneg fun _ _ => opened_nonneg _ _ _)
    (prod_nonneg fun _ _ => least_nonneg hp _)

theorem label_invariant (h : Depends X b) {S : Finset I} (hs : Closed X L S)
    (D : Finset E) (a : Mask I) : label b D L (toggle S a) = label b D L a := by
  unfold label
  congr 1
  apply prod_congr rfl
  intro e he
  unfold opened
  rw [doubled_invariant h hs he]

theorem all_labels (b : E → Mask I → ℝ) (D : Finset E) (a : Mask I) :
    ∑ L ∈ D.powerset, label b D L a = mass b D a := by
  unfold label mass
  rw [← prod_add (fun e => opened b e a) (least b)]
  simp [opened]

theorem label_subset (hK : K ⊆ D) (b : E → Mask I → ℝ) (a : Mask I) :
    (∑ L ∈ D.powerset with K ⊆ L, label b D L a) =
      (∏ e ∈ K, opened b e a) * mass b (D \ K) a := by
  rw [← all_labels,mul_sum]
  symm
  apply sum_bij' (fun L _ => L ∪ K) (fun L _ => L \ K)
  · intro L hL
    have hl := mem_powerset.mp hL
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hl.trans sdiff_subset) hK),subset_union_right⟩
  · intro L hL
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hL).1) (by rfl))
  · intro L hL
    have hl := mem_powerset.mp hL
    ext i
    by_cases hk : i ∈ K
    · have hi : i ∉ L := fun h => (mem_sdiff.mp (hl h)).2 hk
      simp [hk,hi]
    simp [hk]
  · intro L hL
    exact sdiff_union_of_subset (mem_filter.mp hL).2
  · intro L hL
    have hl := mem_powerset.mp hL
    have hd : Disjoint L K := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hl h)).2
    have hd' : D \ (L ∪ K) = (D \ K) \ L := by
      ext i
      simp only [mem_sdiff,mem_union]
      tauto
    unfold label
    rw [prod_union hd,hd']
    ring

theorem force_bound (hK : K ⊆ D) (hp : ∀ e a, 0 ≤ b e a)
    (a : Mask I) (q : E → ℝ) (hq : ∀ e ∈ K, opened b e a ≤ q e * doubled b e a) :
    (∑ L ∈ D.powerset with K ⊆ L, label b D L a) ≤ (∏ e ∈ K, q e) * mass b D a := by
  rw [label_subset hK]
  have hm : 0 ≤ mass b (D \ K) a := prod_nonneg fun _ _ => mul_nonneg (hp _ _) (hp _ _)
  apply (mul_le_mul_of_nonneg_right
    (prod_le_prod (fun _ _ => opened_nonneg _ _ _) hq) hm).trans
  unfold mass
  rw [prod_mul_distrib,mul_assoc,mul_comm (∏ e ∈ K, doubled b e a),prod_sdiff hK]

end XuGap.Su2Construction.Exchange
end

/-! Cancellation for the whole labeled product, before taking the expectation of the connection event. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {X : E → Finset I} {D L K : Finset E}
    {b : E → Mask I → ℝ} {e : E}

variable [DecidableEq E] {f g : Mask I → ℂ} {d r : I → ℝ}

theorem pair_labels (b : E → Mask I → ℝ) (D : Finset E) (f g : Mask I → ℂ) :
    paired (mass b D) f g univ = ∑ L ∈ D.powerset, paired (label b D L) f g univ := by
  unfold paired
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul,← sum_mul,← Complex.ofReal_sum,all_labels]

def connectedMass (X : E → Finset I) (b : E → Mask I → ℝ) (D : Finset E)
    (i j : I) :=
  ∑ a, ∑ L ∈ D.powerset with j ∈ cluster X L i, label b D L a

theorem orientation_bound (h : Depends X b) (hp : ∀ e a, 0 ≤ b e a)
    (hf : Oscillation f d) (hg : Oscillation g r) (D : Finset E) :
    ‖paired (mass b D) f g univ‖ ≤ ∑ i, ∑ j, d i * r j * connectedMass X b D i j := by
  rw [pair_labels]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun L _ => swap_bound
    (fun _ hs => label_invariant h (L:=L) hs D) (label_pos hp _ _) hf hg)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← sum_mul,mul_comm]
  apply le_of_eq
  congr 1
  unfold connectedMass
  rw [sum_comm,sum_filter]

end XuGap.Su2Construction.Exchange
end
