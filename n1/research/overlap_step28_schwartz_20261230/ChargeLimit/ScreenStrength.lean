import ChargeLimit.ScreenExtract

/-! One real number from finite readings. It records the largest positive margin that is frequently attainable at arbitrarily small error. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
variable {p : Triple} {ι : Type} {l g : Filter ι} {P : ι → Triple}
variable {d : ι → ℝ} {t : ℝ}

def scores (l : Filter ι) (P : ι → Triple) (d : ι → ℝ) : Set ℝ :=
  {t | t = 0 ∨ Achieves l P d t}

def strength (l : Filter ι) (P : ι → Triple) (d : ι → ℝ) := sSup (scores l P d)

lemma bounded_scores : BddAbove (scores l P d) := by
  refine ⟨1,?_⟩
  intro u hu
  rcases hu with rfl | h
  · exact zero_le_one
  obtain ⟨i,hi,_⟩ := (h 1 zero_lt_one).exists
  exact hi.trans (margin_le (P i))

theorem nonnegative : 0 ≤ strength l P d :=
  le_csSup bounded_scores (.inl rfl)

theorem strength_pos :
    0 < strength l P d ↔ ∃ t : ℝ, 0 < t ∧ Achieves l P d t := by
  constructor
  · intro h
    by_contra! hn
    refine (not_le_of_gt h) (csSup_le ⟨0,.inl rfl⟩ ?_)
    intro u hu
    rcases hu with rfl | hh
    · exact le_rfl
    exact le_of_not_gt fun h => hn u h hh
  rintro ⟨u,hu,h⟩
  exact hu.trans_le (le_csSup bounded_scores (.inr h))

theorem strength_eq [l.NeBot] (hp : Tendsto P l (𝓝 p)) (hd : Tendsto d l (𝓝 0))
    (hw : 0 < p.2.2) : strength l P d = margin p := by
  have hm := margin_pos.mpr hw
  apply le_antisymm
  · apply csSup_le ⟨0,.inl rfl⟩
    intro u hu
    by_cases ht : 0 < u
    · exact (hu.resolve_left ht.ne').le ht hp
    exact (le_of_not_gt ht).trans hm.le
  apply le_of_forall_lt_imp_le_of_dense
  intro u hu
  exact le_csSup bounded_scores (.inr (frequent_limit hp hd hu))

end ChargeLimit.Screen
