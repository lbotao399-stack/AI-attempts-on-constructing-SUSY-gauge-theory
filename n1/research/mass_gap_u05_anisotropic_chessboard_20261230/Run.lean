import StripBound.Circle

/-! A maximal list can be chosen to start with a prescribed monochromatic run. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {α β : Type*} {H : ℕ} {J : α → α} {T : α → β}
variable {L : List α → ℝ}
variable {m : ℝ} {a : β}
def Streak (H : ℕ) (L : List α → ℝ) (T : α → β) (m : ℝ) (a : β) (k : ℕ) : Prop :=
  ∃ w, w.length = 2*H ∧ L w = m ∧ (w.map T).take k = List.replicate k a

theorem Streak.shorten {k l : ℕ} (h : Streak H L T m a k) (e : l ≤ k) :
    Streak H L T m a l := by
  obtain ⟨w,hb,hc,ht⟩ := h
  refine ⟨w,hb,hc,?_⟩
  simpa only [List.take_take, List.take_replicate, min_eq_left e] using
    congrArg (List.take l) ht

theorem Streak.double (h : Circle H J L) (t : ∀ x, T (J x) = T x)
    (p : 0 < m) (b : Maximum H L m) {k : ℕ} (hs : Streak H L T m a k) (hk : k ≤ H) :
    Streak H L T m a (k+k) := by
  obtain ⟨w, hw, hm, he⟩ := hs
  let l := w.take H
  let u := l.take k
  let v := l.drop k
  have hl : l.length = H := by simp only [l, List.length_take, hw]; omega
  have hu : u.length = k := by simp [u, hl, hk]
  have hv : v.length = H - k := by simp [v, hl]
  have e : u.map T = List.replicate k a := by
    simpa only [u,l,List.map_take,List.take_take,min_eq_left hk] using he
  have h₁ := h.first_half p b (u := l) (v := w.drop H) hl
    (by rw [List.length_drop,hw];omega) (by rwa [List.take_append_drop])
  have h₂ : u ++ v = l := List.take_append_drop k l
  rw [← h₂, mirror_join, ← List.append_assoc] at h₁
  have h₃ := h.rotate (u ++ v ++ mirror J v) (mirror J u) (by
    simp only [List.length_append, mirror_size, hu, hv]; omega)
  rw [h₃] at h₁
  refine ⟨_, ?_, h₁, ?_⟩
  · simp only [List.length_append, mirror_size, hu, hv]
    omega
  · simp only [List.map_append, mirror_map t, e, List.reverse_replicate]
    rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add]
    rw [List.take_append_of_le_length (by simp)]
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

theorem Streak.extend (h : Circle H J L) (t : ∀ x, T (J x) = T x)
    (p : 0 < m) (b : Maximum H L m) (hs : Streak H L T m a 1) :
    ∀ k, k ≤ 2*H → Streak H L T m a k := by
  intro k
  induction k with
  | zero => exact fun _ => hs.shorten (Nat.zero_le _)
  | succ k ih =>
    intro e
    by_cases hk : k = 0
    · simpa only [hk]
    have z := (ih (by omega)).shorten (min_le_left k H)
    exact (z.double h t p b (min_le_right _ _)).shorten (by omega)

#print axioms StripBound.Streak
#print axioms StripBound.Streak.shorten
#print axioms StripBound.Streak.double
#print axioms StripBound.Streak.extend

end StripBound
end
