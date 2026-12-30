import StripBound.Run

/-! The product bound with unrelated costs in the different strips. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {α β : Type*} {H : ℕ} {J : α → α} {T : α → β}
variable {L : List α → ℝ}
variable {A : β → ℝ}
def bill (T : α → β) (A : β → ℝ) (u : List α) := ((u.map T).map A).prod

theorem bill_append (T : α → β) (A : β → ℝ) (u v : List α) :
    bill T A (u ++ v) = bill T A u * bill T A v := by
  simp only [bill,List.map_append,List.prod_append]

theorem bill_mirror (t : ∀ x, T (J x) = T x) (A : β → ℝ) (u : List α) :
    bill T A (mirror J u) = bill T A u := by
  simp only [bill,mirror_map t,List.map_reverse,List.prod_reverse]

theorem bill_pos (T : α → β) (h : ∀ a, 0 < A a) (u : List α) :
    0 < bill T A u := by
  apply List.prod_pos
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact h b

theorem Circle.discount (h : Circle H J L) (t : ∀ x, T (J x) = T x)
    (c : ∀ a, 0 < A a) : Circle H J (fun w => L w / bill T A w) where
  pos u hu := div_nonneg (h.pos u hu) (bill_pos _ c _).le
  rotate u v e := by rw [h.rotate _ _ e,bill_append,bill_append,mul_comm (bill T A u)]
  fold u v hu hv := by
    simp only [bill_append, bill_mirror t, div_pow, ← mul_div_mul_comm, pow_two]
    rw [mul_mul_mul_comm (bill T A u) (bill T A v)]
    apply div_le_div_of_nonneg_right
    · simpa only [pow_two] using h.fold u v hu hv
    · have := bill_pos T c u
      have := bill_pos T c v
      positivity

theorem Circle.from_constant [Finite α] (h : Circle H J L) (t : ∀ x, T (J x) = T x)
    (hp : 1 ≤ H) (b : ∀ a w, w.map T = List.replicate (2*H) a → L w ≤ 1)
    {w : List α} (hw : w.length = 2*H) : L w ≤ 1 := by
  obtain ⟨v,hv,m⟩ := maximal_circle L hw
  have e := m w hw
  by_contra! no
  have p : 0 < L v := by linarith
  have first : ∃ a, Streak H L T (L v) a 1 := by
    cases v with
    | nil => simp only [List.length_nil] at hv; omega
    | cons x u => exact ⟨T x,_,hv,rfl,rfl⟩
  obtain ⟨a,ha⟩ := first
  obtain ⟨q,hq,hf,hr⟩ := ha.extend h t p m (2*H) le_rfl
  rw [List.take_of_length_le (by simp [hq])] at hr
  have := b a q hr
  linarith

theorem Circle.product [Finite α] (h : Circle H J L) (t : ∀ x, T (J x) = T x)
    (hp : 1 ≤ H) (c : ∀ a, 0 < A a)
    (b : ∀ a w, w.map T = List.replicate (2*H) a → L w ≤ A a ^ (2*H))
    {w : List α} (hw : w.length = 2*H) : L w ≤ bill T A w := by
  rw [← div_le_one (bill_pos _ c _)]
  apply (h.discount t c).from_constant t hp _ hw
  intro a u he
  rw [div_le_one (bill_pos _ c _)]
  rw [bill, he, List.map_replicate, List.prod_replicate]
  exact b a u he

#print axioms StripBound.bill
#print axioms StripBound.bill_append
#print axioms StripBound.bill_mirror
#print axioms StripBound.bill_pos
#print axioms StripBound.Circle.discount
#print axioms StripBound.Circle.from_constant
#print axioms StripBound.Circle.product

end StripBound
end
