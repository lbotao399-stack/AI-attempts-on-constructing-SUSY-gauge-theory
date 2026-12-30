import ToVGClaim

/-! Extract the earliest support without presupposing an order on the letters. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
open GoT OsReflection
namespace GapWords
variable {L : Type} {R : Alphabet L} {a b c : L}

theorem earlier_chain (k : (R.foot b).Nonempty) (u : earlier R a b) (v : earlier R b c) :
    earlier R a c := by
  obtain ⟨y,hy⟩ := k
  exact fun x hx z hz => lt_trans (u x hx y hy) (v y hy z hz)

theorem first (w : List L) (z : w ≠ []) (k : ∀ a ∈ w, (R.foot a).Nonempty)
    (j : w.Pairwise (fun a b => earlier R a b ∨ earlier R b a)) :
    ∃ (p q : List L) (a : L), w = p ++ a :: q ∧ ∀ b ∈ p ++ q, earlier R a b := by
  induction w with
  | nil => exact (z rfl).elim
  | cons a w ih =>
    by_cases e : w = []
    · subst w
      exact ⟨[],[],a,rfl,by simp⟩
    obtain ⟨g,h⟩ := List.pairwise_cons.mp j
    obtain ⟨p,q,b,rfl,m⟩ := ih e (fun c hc => k c (List.mem_cons_of_mem _ hc)) h
    have y : b ∈ p ++ b :: q := by simp
    rcases g b y with u|v
    · refine ⟨[],p ++ b :: q,a,rfl,?_⟩
      intro c hc
      have kb := k b (List.mem_cons_of_mem _ y)
      simp only [List.nil_append,List.mem_append,List.mem_cons] at hc
      rcases hc with l | rfl | r
      · exact earlier_chain kb u (m c (List.mem_append_left _ l))
      · exact u
      · exact earlier_chain kb u (m c (List.mem_append_right _ r))
    · refine ⟨a :: p,q,b,rfl,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | d
      · exact v
      exact m c d

theorem gap (w : List L) (r : ℝ)
    (h : ∀ a ∈ w, (R.foot a).Nonempty ∧ IsCompact (R.foot a) ∧ ∀ x ∈ R.foot a, r < x 0) :
    ∃ t : ℝ, r < t ∧ ∀ a ∈ w, ∀ x ∈ R.foot a, t < x 0 := by
  induction w with
  | nil => exact ⟨r+1,lt_add_one _,by simp⟩
  | cons a w ih =>
    obtain ⟨n,c,b⟩ := h a List.mem_cons_self
    have d : Continuous (fun x : E4 => x 0) := by fun_prop
    obtain ⟨y,u,e⟩ := c.exists_isMinOn n d.continuousOn
    obtain ⟨s,hs,m⟩ := exists_between (b y u)
    obtain ⟨t,ht,p⟩ := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    refine ⟨min s t,lt_min hs ht,?_⟩
    intro v hv x hx
    rcases List.mem_cons.mp hv with rfl | i
    · exact (min_le_left _ _).trans_lt (m.trans_le (e hx))
    exact (min_le_right _ _).trans_lt (p v i x hx)

#print axioms GapWords.earlier_chain
#print axioms GapWords.first
#print axioms GapWords.gap
end GapWords
