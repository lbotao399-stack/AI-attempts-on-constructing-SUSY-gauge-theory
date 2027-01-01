import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.Finite

/-!
# A finite set of periods at each tail

A lower margin may recur on every rectangular subsequence even when
every single period misses the margin at arbitrarily fine cutoffs.
There is a criterion involving only finite sets of periods.
-/

open Filter
namespace SectorGap.Window

def Cover (P : ℕ → ℕ → Prop) : Prop :=
  ∀ p : ℕ → ℕ, StrictMono p →
    ∃ k : ℕ, ∀ᶠ N in atTop, ∃ i ≤ k, P (p i) N

def Recurrent (P : ℕ → ℕ → Prop) : Prop :=
  ∀ p e : ℕ → ℕ, StrictMono p → StrictMono e →
    ∃ᶠ i in atTop, ∃ᶠ N in atTop, P (p i) (e N)

variable {P : ℕ → ℕ → Prop}

theorem cover_of_eventual (a : ∀ᶠ i in atTop, ∀ᶠ N in atTop, P i N) :
    Cover P := by
  intro p hp
  obtain ⟨k,b⟩ := (hp.tendsto_atTop.eventually a).exists
  exact ⟨k,b.mono fun N h => ⟨k,le_rfl,h⟩⟩

theorem Cover.recurrent (a : Cover P) : Recurrent P := by
  intro p e hp he
  by_contra h
  obtain ⟨j,hj⟩ := eventually_atTop.1 (not_frequently.mp h)
  have hq : StrictMono (fun i => p (i+j)) :=
    fun _ _ h => hp (Nat.add_lt_add_right h _)
  obtain ⟨k,w⟩ := a _ hq
  have u : ∀ᶠ N in atTop, ∀ i ∈ Finset.range (k+1), ¬P (p (i+j)) (e N) :=
    (eventually_all_finset _).2 fun i _ => not_frequently.mp (hj _ (Nat.le_add_left j i))
  obtain ⟨N,z,i,l,t⟩ := (u.and (he.tendsto_atTop.eventually w)).exists
  exact z i (Finset.mem_range.mpr (Nat.lt_succ_of_le l)) t

theorem Recurrent.cover (a : Recurrent P) : Cover P := by
  intro p hp
  by_contra h
  have b (k : ℕ) : ∃ᶠ N in atTop, ¬∃ i ≤ k, P (p i) N := by
    intro hx
    exact h ⟨k,hx.mono fun _ a => not_not.mp a⟩
  obtain ⟨e,he,u⟩ := extraction_forall_of_frequently b
  obtain ⟨i,hi⟩ := (a _ _ hp he).exists
  obtain ⟨N,l,q⟩ := frequently_atTop.1 hi i
  exact u N ⟨i,l,q⟩

theorem iff_recurrent : Cover P ↔ Recurrent P :=
  ⟨Cover.recurrent,Recurrent.cover⟩

theorem Cover.mono {Q : ℕ → ℕ → Prop} (a : Cover P)
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, P i N → Q i N) : Cover Q := by
  apply Recurrent.cover
  intro p e hp he
  exact ((a.recurrent p e hp he).and_eventually (hp.tendsto_atTop.eventually h)).mono
    fun _ j => (j.1.and_eventually (he.tendsto_atTop.eventually j.2)).mono fun _ t => t.2 t.1

/-- A two-sided estimate of the chosen compensated vacuum allows
testing the covered insertion without dividing by a partition function. -/
theorem absolute {Z A w : ℕ → ℕ → ℝ} {a U : ℝ} (ha : 0 < a) (hU : 0 < U)
    (v : ∀ᶠ i in atTop, ∀ᶠ N in atTop, a ≤ Real.exp (-w i N) * Z i N ∧
      Real.exp (-w i N) * Z i N ≤ U) :
    (∃ c > 0, Cover (fun i N => c * Z i N ≤ A i N)) ↔
      ∃ b > 0, Cover (fun i N => b ≤ Real.exp (-w i N) * A i N) := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c*a,mul_pos hc ha,h.mono ?_⟩
    filter_upwards [v] with i hi
    filter_upwards [hi] with N hn
    intro z
    refine (mul_le_mul_of_nonneg_left hn.1 hc.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left z (Real.exp_pos _).le
  · rintro ⟨b,hb,h⟩
    refine ⟨b/U,div_pos hb hU,h.mono ?_⟩
    filter_upwards [v] with i hi
    filter_upwards [hi] with N hn
    intro z
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (-w i N))
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hn.2 (div_pos hb hU).le).trans
      ((div_mul_cancel₀ b hU.ne').trans_le z)

/-- Sufficient even when the summands are signed. The weights can
depend on the cutoff and need only be positive on the chosen terms. -/
theorem of_sum {Z A : ℕ → ℕ → ℝ} {c : ℝ}
    (a : ∀ p : ℕ → ℕ, StrictMono p → ∃ k : ℕ, ∀ᶠ N in atTop,
      ∃ (s : Finset ℕ) (w : ℕ → ℝ), s.Nonempty ∧ (∀ i ∈ s, i ≤ k) ∧
        (∀ i ∈ s, 0 < w i) ∧
        ∑ i ∈ s, w i * (c * Z (p i) N) ≤ ∑ i ∈ s, w i * A (p i) N) :
    Cover fun i N => c * Z i N ≤ A i N := by
  intro p hp
  obtain ⟨k,b⟩ := a p hp
  refine ⟨k,?_⟩
  filter_upwards [b] with N h
  obtain ⟨s,w,ne,lim,pos,price⟩ := h
  by_contra bad
  apply not_lt_of_ge price
  exact Finset.sum_lt_sum_of_nonempty ne fun i hi =>
    mul_lt_mul_of_pos_left (lt_of_not_ge fun z => bad ⟨i,lim i hi,z⟩) (pos i hi)

/-- Strict separation at the level of arrays. This makes no assertion
about a choice of magnetic parameters. -/
theorem strict :
    ∃ P : ℕ → ℕ → Prop, Cover P ∧ ∀ i, ∃ᶠ N in atTop, ¬P i N := by
  refine ⟨fun i N => i ≠ (Nat.unpair N).1,?_,?_⟩
  · intro p hp
    refine ⟨1,Eventually.of_forall fun N => ?_⟩
    by_cases h : p 0 = (Nat.unpair N).1
    · exact ⟨1,le_rfl,fun x => (hp (Nat.zero_lt_one)).ne (h.trans x.symm)⟩
    exact ⟨0,Nat.zero_le _,h⟩
  intro i
  exact frequently_atTop.2 fun n => ⟨Nat.pair i n,Nat.right_le_pair _ _,by simp⟩

end SectorGap.Window

#print axioms SectorGap.Window.cover_of_eventual
#print axioms SectorGap.Window.Cover.recurrent
#print axioms SectorGap.Window.Recurrent.cover
#print axioms SectorGap.Window.iff_recurrent
#print axioms SectorGap.Window.Cover.mono
#print axioms SectorGap.Window.absolute
#print axioms SectorGap.Window.of_sum
#print axioms SectorGap.Window.strict
