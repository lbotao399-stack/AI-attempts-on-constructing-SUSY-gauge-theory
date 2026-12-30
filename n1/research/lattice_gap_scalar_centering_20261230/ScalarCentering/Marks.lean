import ScalarCentering.Envelope

/-! The marks refer to the same fine test. In particular the leading stencil
is an arbitrary common value and cancels identically. -/
namespace ScalarCentering

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A cutoff array. Only the indices strictly below N will be used. -/
structure Levels (X : Box) (N : ℕ) (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] where
  c : ∀ t, Density (X.m t N) E G

variable {X : Box} {N s : ℕ} (R : Levels X N E G) (f : Point → E)

def Priced (C ε : ℝ) : Prop :=
  ∀ t < N, OneRoot (X.a t) (X.a N) (resolution X.L t) (price X.L C ε t) (R.c t)

noncomputable def original (t : ℕ) := raw (X.n t) (X.a N) (R.c t) f
noncomputable def uniform (t : ℕ) := averaged (X.n t) (X.a N) (R.c t) f
noncomputable def fluctuation (t : ℕ) := original R f t - uniform R f t

noncomputable def kept (s : ℕ) (lead : G) :=
  lead - ∑ t ∈ Finset.Ico s N, original R f t

noncomputable def translated (lead : G) :=
  lead - ∑ t ∈ Finset.range N, uniform R f t

theorem common_mean {t : ℕ} (ht : t ≤ N) :
    uniform R f t = mean (fun r => R.c t r (fineTotal (X.n N) (X.a N) f)) := by
  unfold uniform averaged
  rw [same_cutoff X ht]

/-- The microscopic expectation e enters with opposite signs. -/
theorem vacuum_cancels (lead e : G) :
    lead - e + (e - ∑ t ∈ Finset.range N, uniform R f t) = translated R f lead := by
  unfold translated
  abel

/-- Equation (19a) as an identity in the target space. -/
theorem mark_split (hs : s ≤ N) (lead : G) :
    kept R f s lead - translated R f lead =
      (∑ t ∈ Finset.range s, uniform R f t) -
      ∑ t ∈ Finset.Ico s N, fluctuation R f t := by
  unfold kept translated fluctuation
  rw [Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico (uniform R f) hs]
  abel

end ScalarCentering

#print axioms ScalarCentering.common_mean
#print axioms ScalarCentering.vacuum_cancels
#print axioms ScalarCentering.mark_split
