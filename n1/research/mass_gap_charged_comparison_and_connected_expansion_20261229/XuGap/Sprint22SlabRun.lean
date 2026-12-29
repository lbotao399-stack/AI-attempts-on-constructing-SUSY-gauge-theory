import Mathlib.Data.List.Rotate
import Mathlib.Data.Real.CompleteField
import Mathlib.Tactic.Linarith

/-! Deterministic version of the stopped half-reflection argument.
Only the label word rotates. The reading lives on possibly infinitely
many decorated states, with no equality assumed for identical words. -/
noncomputable section
namespace XuGap.Sprint22
open List

/-- Cut immediately before a run of k symbols. The first reflected
word has a cyclic run of length 2 min(k,m), strictly longer than k.
In particular the number of slabs need not be a power of two. -/
theorem longer_run {β : Type*} {m k : ℕ} (hk : 0 < k) (hlt : k < 2 * m)
    {l : List β} (hl : l.length = 2 * m) {b : β} {tail : List β}
    (h : l ~r (replicate k b ++ tail)) :
    ∃ a c rest : List β, a.length = m ∧ c.length = m ∧ l ~r (a ++ c) ∧
      k < min k m + min k m ∧
      (a.reverse ++ a) ~r (replicate (min k m + min k m) b ++ rest) := by
  let r := min k m
  let t := replicate (k - r) b ++ tail
  have ht : l ~r (replicate r b ++ t) := by
    unfold t
    rw [← append_assoc, ← replicate_add, Nat.add_sub_of_le (show r ≤ k from min_le_left _ _)]
    exact h
  have len := ht.perm.length_eq
  rw [hl, length_append, length_replicate] at len
  have hr : r ≤ m := min_le_right _ _
  let u := t.take (m - r)
  let v := t.drop (m - r)
  refine ⟨replicate r b ++ u,v,u ++ u.reverse,?_,?_,?_,by omega,?_⟩
  · simp only [length_append, length_replicate, u, length_take]
    omega
  · simp only [v, length_drop]
    omega
  · rw [append_assoc, show u ++ v = t from take_append_drop _ _]
    exact ht
  · rw [reverse_append, reverse_replicate, replicate_add]
    simp only [append_assoc]
    simpa only [append_assoc] using (isRotated_append (l := u.reverse)
      (l' := replicate r b ++ (replicate r b ++ u)))

/-- A bounded subaverage cannot have a supremum above its value on
constant words. Only one child needs the longer run. No positivity
of the initial reading and no attained maximum are required. -/
theorem slab_maximum {α β : Type*} {m : ℕ} (hm : 0 < m)
    (view : α → List β) (W : α → ℝ)
    (hlen : ∀ x, (view x).length = 2 * m)
    (hbound : ∃ U, ∀ x, W x ≤ U)
    (hflat : ∀ x b, view x ~r replicate (2 * m) b → W x ≤ 1)
    (hcut : ∀ x (a c : List β), a.length = m → c.length = m → view x ~r (a ++ c) →
      ∃ y z, view y ~r (a.reverse ++ a) ∧ 2 * W x ≤ W y + W z) :
    ∀ x, W x ≤ 1 := by
  intro x₀
  obtain ⟨U,hU⟩ := hbound
  let S := sSup (Set.range W)
  have hb : BddAbove (Set.range W) := ⟨U, by rintro _ ⟨x,rfl⟩; exact hU x⟩
  have hs : ∀ x, W x ≤ S := fun x => le_csSup hb (Set.mem_range_self x)
  by_contra! hx
  have hS : 1 < S := hx.trans_le (hs x₀)
  have gap : ∀ n : ℕ, ∃ A : ℝ, A < S ∧
      ∀ (x : α) (b : β) (k : ℕ) (tail : List β), 0 < k → 2 * m ≤ k + n →
        view x ~r (replicate k b ++ tail) → W x ≤ A := by
    have stop : ∀ (x : α) (b : β) (k : ℕ) (tail : List β), 2 * m ≤ k →
        view x ~r (replicate k b ++ tail) → W x ≤ 1 := by
      intro x b k tail hk hw
      have he := hw.perm.length_eq
      rw [hlen, length_append, length_replicate] at he
      have ht : tail = [] := length_eq_zero_iff.mp (by omega)
      rw [ht, append_nil, show k = 2 * m by omega] at hw
      exact hflat x b hw
    intro n
    induction n with
    | zero =>
      exact ⟨1,hS,fun x b k t _ hk hw => stop x b k t (by omega) hw⟩
    | succ n ih =>
      obtain ⟨A,hA,ha⟩ := ih
      refine ⟨max 1 ((A + S) / 2), max_lt hS (by linarith), ?_⟩
      intro x b k t hk hkn hw
      by_cases hstop : 2 * m ≤ k
      · exact (stop x b k t hstop hw).trans (le_max_left _ _)
      obtain ⟨a,c,rest,la,lc,hac,hk',hnext⟩ :=
        longer_run hk (lt_of_not_ge hstop) (hlen x) hw
      obtain ⟨y,z,hy,havg⟩ := hcut x a c la lc hac
      have hlt := ha y b _ rest (by omega) (by omega) (hy.trans hnext)
      exact le_trans (by linarith [hs z] : W x ≤ (A + S) / 2) (le_max_right _ _)
  obtain ⟨A,hA,ha⟩ := gap (2 * m)
  have hall : ∀ x, W x ≤ A := by
    intro x
    cases he : view x with
    | nil => have h := hlen x; rw [he, length_nil] at h; omega
    | cons b t => exact ha x b 1 t (by omega) (by omega) (by rw [he]; exact IsRotated.refl _)
  exact (not_le_of_gt hA) (csSup_le ⟨W x₀, Set.mem_range_self x₀⟩ (by
    rintro _ ⟨x,rfl⟩
    exact hall x))

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.longer_run
#print axioms XuGap.Sprint22.slab_maximum
