import LatticeGap.Xi.Root
import XuGap.NativeFunctionalOrderedLimits947

/-! U16: the extraction step of `PeriodicFunctional`, for countably many words. -/

noncomputable section
open scoped Topology
open Filter GoT GoT.Theory LatticeGap.Xi

namespace LatticeGap.U16

/-- One choice of periods and cutoffs for a countable list of doubly indexed sequences. -/
theorem select (F : ℕ → ℕ → ℕ → ℂ)
    (h : ∀ k, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖F k i N‖ ≤ C) :
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧
      ∀ k, ∃ c, IterLim (fun i N => F k (q i) (e N)) c := by
  classical
  let good : ℕ → ℕ → Prop := fun k i => ∃ C : ℝ, ∀ᶠ N in atTop, ‖F k i N‖ ≤ C
  let G : ℕ → ℕ → ℂ := fun j N =>
    if good j.unpair.1 j.unpair.2 then F j.unpair.1 j.unpair.2 N else 0
  obtain ⟨e, he, lim⟩ := XuGap.NativeFunctionalDiagonal947.bounded_complex_tests G (by
    intro j
    by_cases hg : good j.unpair.1 j.unpair.2
    · obtain ⟨C, hC⟩ := hg
      exact ⟨C, hC.mono fun N hN => by simpa [G, show good j.unpair.1 j.unpair.2 from ⟨C, hC⟩] using hN⟩
    · exact ⟨0, Eventually.of_forall fun N => by simp [G, hg]⟩)
  choose v hv using lim
  have key : ∀ k i, good k i → Tendsto (fun N => F k i (e N)) atTop (𝓝 (v (Nat.pair k i))) := by
    intro k i hg
    simpa [G, hg] using hv (Nat.pair k i)
  obtain ⟨q, hq, lim2⟩ := XuGap.NativeFunctionalDiagonal947.bounded_complex_tests
    (fun k i => v (Nat.pair k i)) (by
      intro k
      obtain ⟨C, hC⟩ := h k
      refine ⟨C, hC.mono fun i hi => ?_⟩
      exact le_of_tendsto (key k i ⟨C, hi⟩).norm (he.tendsto_atTop.eventually hi))
  refine ⟨q, e, hq, he, fun k => ?_⟩
  obtain ⟨c, hc⟩ := lim2 k
  obtain ⟨C, hC⟩ := h k
  exact ⟨c, fun i => v (Nat.pair k (q i)),
    (hq.tendsto_atTop.eventually hC).mono fun i hi => key k (q i) ⟨C, hi⟩, hc⟩

variable {P : Programme}

/-- **U16, first step.** Bounded correlation functions of P, for a countable list of words, converge
along one further choice of periods and cutoffs, and limits of A are kept. -/
theorem periodic_extraction (X : Auxiliary P) (s : Selection P.R) (l : ℕ → Word Label)
    (bound : ∀ k, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.corr (s.p i) (s.c N) (l k)‖ ≤ C) :
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧
      (∀ k, ∃ c, IterLim (fun i N => X.corr (s.p (q i)) (s.c (e N)) (l k)) c) ∧
      ∀ (F : ℕ → ℕ → ℂ) (c : ℂ), IterLim (fun i N => F (s.p i) (s.c N)) c →
        IterLim (fun i N => F (s.p (q i)) (s.c (e N))) c := by
  obtain ⟨q, e, hq, he, h⟩ := select (fun k i N => X.corr (s.p i) (s.c N) (l k)) bound
  exact ⟨q, e, hq, he, h, fun F c hF => hF.sub hq he⟩

end LatticeGap.U16
