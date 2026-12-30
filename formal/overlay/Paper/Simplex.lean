import Mathlib

/-! # Simultaneous choices for the index comparison

Use the dependency degree of the four-dimensional triangulation.
All bad events are measurable. Independence is required of the joint
event on any subcollection of non-neighbors, not just of each pair.
The proof is included to keep the threshold independent of the volume. -/

namespace Paper.Simplex
open Finset MeasureTheory
noncomputable section
variable {ι Ω : Type*} [DecidableEq ι]

private theorem peel (p : Finset ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    {s t : Finset ι} (ht : t ⊆ s)
    (h : ∀ u, u ⊂ s → ∀ i, i ∉ u → c * p u ≤ p (insert i u)) :
    c^(s.card - t.card) * p t ≤ p s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases e : t = s
    · simp [e]
    obtain ⟨i,hi,hj⟩ := exists_of_ssubset (ht.ssubset_of_ne e)
    have a := erase_ssubset hi
    have u : t ⊆ s.erase i := subset_erase.mpr ⟨ht,hj⟩
    have k := ih _ a u (fun w hw => h w (hw.trans a))
    have l := h _ a i (notMem_erase _ _)
    rw [insert_erase hi] at l
    have m : s.card-t.card=(s.erase i).card-t.card+1 := by
      have f := card_le_card u
      have g := card_erase_add_one hi
      omega
    rw [m,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left k hc).trans l

def avoid (bad : ι → Set Ω) (s : Finset ι) : Set Ω := {ω | ∀ i ∈ s, ω ∉ bad i}

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem local_choice [Fintype ι] (bad : ι → Set Ω) (m : ∀ i, MeasurableSet (bad i))
    (nb : ι → Finset ι) (d : ℕ) (deg : ∀ i, (nb i).card ≤ d)
    (ind : ∀ i s, i ∉ s → Disjoint s (nb i) →
       μ.real (avoid bad s ∩ bad i) = μ.real (avoid bad s) * μ.real (bad i))
    {c : ℝ} (hc : 0 < c) (h : c ≤ 1)
    (low : ∀ i, μ.real (bad i) ≤ (1-c)*c^d) :
    c^(Fintype.card ι) ≤ μ.real (avoid bad univ) := by
  let p (s : Finset ι) := μ.real (avoid bad s)
  have step (s : Finset ι) : ∀ i, i ∉ s → c * p s ≤ p (insert i s) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro i hi
      let t := s \ nb i
      have ts : t ⊆ s := sdiff_subset
      have n : s.card-t.card ≤ d := by
        rw [← card_sdiff_of_subset ts]
        refine (card_le_card ?_).trans (deg i)
        intro j hj
        by_contra z
        exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,z⟩)
      have a : c^d * p t ≤ p s :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc.le h n)
          measureReal_nonneg).trans (peel p hc.le ts ih)
      have b : Disjoint t (nb i) := disjoint_left.mpr (fun _ hj => (mem_sdiff.mp hj).2)
      have f : avoid bad (insert i s) = avoid bad s \ bad i := by
        ext ω
        simp [avoid,and_comm]
      have g : μ.real (avoid bad s ∩ bad i) ≤ (1-c)*p s := by
        apply le_trans (b:=μ.real (avoid bad t ∩ bad i))
        · exact measureReal_mono (fun ω z => ⟨fun j hj => z.1 j (ts hj),z.2⟩)
        rw [ind i t (fun z => hi (ts z)) b]
        apply (mul_le_mul_of_nonneg_left (low i) measureReal_nonneg).trans
        rw [mul_comm (μ.real _),mul_assoc]
        exact mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h)
      have z := measureReal_inter_add_sdiff (μ:=μ) (s:=avoid bad s) (m i)
      rw [← f] at z
      unfold p at *
      linarith only [g,z]
  have a := peel p hc.le (empty_subset (univ : Finset ι)) (fun u _ => step u)
  simpa [p,avoid] using a

theorem price : (9375:ℝ)/64^4 ≤ (1-599/600)*(599/600)^599 := by
  rw [show 1-(599:ℝ)/600 = 1/600 by norm_num,div_pow,div_mul_div_comm]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show (9375:ℕ)*(600*600^599) ≤ (1*599^599)*64^4 by decide +kernel)

theorem choose_all [Fintype ι] (bad : ι → Set Ω) (m : ∀ i, MeasurableSet (bad i))
    (nb : ι → Finset ι) (deg : ∀ i, (nb i).card ≤ 599)
    (ind : ∀ i s, i ∉ s → Disjoint s (nb i) →
       μ.real (avoid bad s ∩ bad i) = μ.real (avoid bad s) * μ.real (bad i))
    (low : ∀ i, μ.real (bad i) ≤ 9375/64^4) :
    ∃ ω, ∀ i, ω ∉ bad i := by
  have a := local_choice μ bad m nb 599 deg ind (by norm_num : 0 < (599:ℝ)/600)
    (by norm_num) (fun i => (low i).trans price)
  have h : 0 < μ.real (avoid bad univ) := lt_of_lt_of_le (by positivity) a
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero
    (show μ (avoid bad univ) ≠ 0 from fun e => by simp [Measure.real,e] at h)
  exact ⟨ω,fun i => hω i (mem_univ i)⟩

end
end Paper.Simplex
