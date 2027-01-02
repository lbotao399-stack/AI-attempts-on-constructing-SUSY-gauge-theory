import Su2Exchange.Orientations

/-! Delete the first edge along a connection without resampling any labels. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable [DecidableEq E] {X : E → Finset I} {L D : Finset E} {i j : I}

/-- A first hyperedge can be removed altogether when looking for the
continuation. This keeps the prescribed labels distinct, even with repeated
or coincident supports. -/
theorem first_edge (h : j ∈ cluster X L i) (hn : i ≠ j) :
    ∃ e ∈ L, i ∈ X e ∧ ∃ k ∈ (X e).erase i, j ∈ cluster X (L.erase e) k := by
  let S := insert i ((L.filter fun e => i ∈ X e).biUnion fun e =>
    ((X e).erase i).biUnion (cluster X (L.erase e)))
  have hs (u : I) : u ∈ S ↔ u = i ∨
      ∃ e ∈ L, i ∈ X e ∧ ∃ k ∈ (X e).erase i, u ∈ cluster X (L.erase e) k := by
    simp only [S,mem_insert,mem_biUnion,mem_filter,and_assoc]
  have direct (u : I) (e : E) (he : e ∈ L) (hi : i ∈ X e) (hu : u ∈ X e) :
      u ∈ S := by
    by_cases h' : u = i
    · exact (hs u).mpr (.inl h')
    exact (hs u).mpr (.inr ⟨e,he,hi,u,mem_erase.mpr ⟨h',hu⟩,mem_cluster.mpr join_self⟩)
  have hc : Closed X L S := by
    intro e he u hu v hv hu'
    rcases (hs u).mp hu' with rfl|⟨f,hf,hi,k,hk,hu⟩
    · exact direct v e he hu hv
    by_cases hef : e = f
    · subst f
      exact direct v e he hi hv
    exact (hs v).mpr (.inr ⟨f,hf,hi,k,hk,
      cut_cluster e (mem_erase.mpr ⟨hef,he⟩) u (by assumption) v hv hu⟩)
  exact ((hs j).mp (mem_cluster.mp h S hc (mem_insert_self _ _))).resolve_left (Ne.symm hn)

theorem first_restricted (h : j ∈ cluster X (L ∩ D) i) (hn : i ≠ j) :
    ∃ e ∈ D, i ∈ X e ∧ ∃ k ∈ (X e).erase i, e ∈ L ∧
      j ∈ cluster X (L ∩ D.erase e) k := by
  obtain ⟨e,he,hi,k,hk,hj⟩ := first_edge h hn
  have h' : (L ∩ D).erase e = L ∩ D.erase e := by
    ext u
    simp only [mem_erase,mem_inter]
    tauto
  rw [h'] at hj
  exact ⟨e,(mem_inter.mp he).2,hi,k,hk,(mem_inter.mp he).1,hj⟩

end XuGap.Su2Construction.Exchange
end

/-! A union bound for an arbitrary correlated law on the finite set of active labels. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable [DecidableEq E] {X : E → Finset I} {L D K : Finset E}
    {i j : I} {W : Finset E → ℝ}


/-- Test a connection using the labels left in D, requiring all the
labels in K to be active. K is kept out of D in the recursive bound. -/
def reached (X : E → Finset I) (W : Finset E → ℝ) (K D : Finset E) (i j : I)
    (L : Finset E) :=
  if K ⊆ L ∧ j ∈ cluster X (L ∩ D) i then W L else 0

theorem reached_pos (hp : 0 ≤ W L) (K D : Finset E) (i j : I) :
    0 ≤ reached X W K D i j L := by
  unfold reached
  split <;> simp_all

theorem alternatives (hp : 0 ≤ W L) (hn : i ≠ j) (K D : Finset E) (X : E → Finset I) :
    reached X W K D i j L ≤
      ∑ e ∈ D with i ∈ X e, ∑ k ∈ (X e).erase i,
        reached X W (insert e K) (D.erase e) k j L := by
  by_cases ht : K ⊆ L ∧ j ∈ cluster X (L ∩ D) i
  · obtain ⟨e,he,hi,k,hk,hl,hj⟩ := first_restricted ht.2 hn
    rw [reached,if_pos ht]
    apply le_trans _ (single_le_sum
      (fun _ _ => sum_nonneg fun _ _ => reached_pos hp _ _ _ _) (mem_filter.mpr ⟨he,hi⟩))
    apply le_trans _ (single_le_sum (fun _ _ => reached_pos hp _ _ _ _) hk)
    rw [reached,if_pos ⟨insert_subset hl ht.1,hj⟩]
  rw [reached,if_neg ht]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => reached_pos hp _ _ _ _

variable [Fintype E]

def price (X : E → Finset I) (W : Finset E → ℝ) (K D : Finset E) (i j : I) :=
  ∑ L, reached X W K D i j L

theorem price_rec (hp : ∀ L, 0 ≤ W L) (hn : i ≠ j) (K D : Finset E) (X : E → Finset I) :
    price X W K D i j ≤
      ∑ e ∈ D with i ∈ X e, ∑ k ∈ (X e).erase i, price X W (insert e K) (D.erase e) k j := by
  unfold price
  apply (sum_le_sum fun L _ => alternatives (hp L) hn K D X).trans
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  rw [sum_comm]

def Forced (W : Finset E → ℝ) (A : ℝ) (q : E → ℝ) : Prop :=
  ∀ K : Finset E, (∑ L, if K ⊆ L then W L else 0) ≤ A * ∏ e ∈ K, q e

theorem price_diagonal {A : ℝ} {q : E → ℝ} (h : Forced W A q) (X : E → Finset I)
    (K D : Finset E) (i : I) :
    price X W K D i i ≤ A * ∏ e ∈ K, q e := by
  simpa only [price,reached,mem_cluster,join_self,and_true] using h K

end XuGap.Su2Construction.Exchange
end

/-! Exponential connection bound by finite deletion. The path never pays for the same label twice. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable [DecidableEq E] {X : E → Finset I} {L D K : Finset E}
    {i j : I} {W : Finset E → ℝ}


variable {A t : ℝ} {q : E → ℝ} {ρ : I → I → ℝ}

/-- The weight of a step can use the exact distance to each endpoint
instead of a common upper bound on the diameter. -/
def Row [Fintype E] (X : E → Finset I) (q : E → ℝ) (ρ : I → I → ℝ) (t : ℝ) (i : I) :=
  ∑ e with i ∈ X e, ∑ k ∈ (X e).erase i, q e * Real.exp (t * ρ i k)

omit [Fintype I] [DecidableEq E] in
theorem row_subset [Fintype E] (hq : ∀ e, 0 ≤ q e)
    (h : Row X q ρ t i ≤ 1) (D : Finset E) :
    (∑ e ∈ D with i ∈ X e, ∑ k ∈ (X e).erase i, q e * Real.exp (t * ρ i k)) ≤ 1 := by
  apply le_trans _ h
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ D))
    fun e _ _ => sum_nonneg fun _ _ => mul_nonneg (hq e) (Real.exp_pos _).le

variable [Fintype E]

theorem descend (ha : 0 ≤ A) (hq : ∀ e, 0 ≤ q e) (ht : 0 ≤ t)
    (hd : ∀ i, ρ i i = 0) (htri : ∀ i j k, ρ i k ≤ ρ i j + ρ j k)
    (hrow : ∀ i, Row X q ρ t i ≤ 1)
    (hp : ∀ L, 0 ≤ W L) (h : Forced W A q) (hdj : Disjoint K D) (i j : I) :
    price X W K D i j ≤ (A * ∏ e ∈ K, q e) * Real.exp (-t * ρ i j) := by
  induction D using Finset.strongInductionOn generalizing K i with
  | _ D ih =>
    by_cases hij : i = j
    · subst j
      rw [hd,mul_zero,Real.exp_zero,mul_one]
      exact price_diagonal h X _ _ _
    have hK : 0 ≤ A * ∏ e ∈ K, q e := mul_nonneg ha (prod_nonneg fun e _ => hq e)
    apply (price_rec hp hij K D X).trans
    have h1 := mul_le_mul_of_nonneg_right (row_subset hq (hrow i) D)
      (mul_nonneg hK (Real.exp_pos (-t * ρ i j)).le)
    rw [one_mul] at h1
    apply le_trans _ h1
    rw [sum_mul]
    apply sum_le_sum
    intro e he
    have he' := (mem_filter.mp he).1
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    have hnew : Disjoint (insert e K) (D.erase e) :=
      disjoint_insert_left.mpr ⟨by simp,hdj.mono_right (erase_subset _ _)⟩
    apply (ih (D.erase e) (erase_ssubset he') hnew k).trans
    have hne : e ∉ K := fun hk => disjoint_left.mp hdj hk he'
    rw [prod_insert hne]
    have hexp : Real.exp (-t * ρ k j) ≤ Real.exp (t * ρ i k) * Real.exp (-t * ρ i j) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (htri i k j) ht]
    apply (mul_le_mul_of_nonneg_left hexp
      (mul_nonneg ha (mul_nonneg (hq e) (prod_nonneg fun _ _ => hq _)))).trans
    exact le_of_eq (by ring)

/-- Uniform exponential connection bound. The distinct-label estimate
suffices even at weighted row one. -/
theorem connection (ha : 0 ≤ A) (hq : ∀ e, 0 ≤ q e) (ht : 0 ≤ t)
    (hd : ∀ i, ρ i i = 0) (htri : ∀ i j k, ρ i k ≤ ρ i j + ρ j k)
    (hrow : ∀ i, Row X q ρ t i ≤ 1)
    (hp : ∀ L, 0 ≤ W L) (h : Forced W A q) (i j : I) :
    (∑ L, if j ∈ cluster X L i then W L else 0) ≤ A * Real.exp (-t * ρ i j) := by
  simpa only [price,reached,inter_univ,empty_subset,true_and,prod_empty,mul_one] using
    descend ha hq ht hd htri hrow hp h (disjoint_empty_left (s:=univ)) i j

end XuGap.Su2Construction.Exchange
end
