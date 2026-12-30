import XuGap.CommonTail

/-!
# Selection with a bound on the cutoff readings which exist

The second estimate only applies to limits. It need not hold for
any finite cutoff, or for a default choice of a limit on divergent
sequences.
-/

noncomputable section
open LatticeGap GoT Filter Topology
namespace XuGap.CommonOS

variable {tr : Trajectory} (R : Renormalization tr)

def ReadingBounds (c : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (V : Fin k → Label) (ρ ε : ℝ), 0 < ε →
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ᶠ i in atTop, ∀ f, Admissible ρ ε f →
      ∀ z : ℂ, Tendsto (fun N => R.corr i (c N) V f) atTop (𝓝 z) →
      ‖z‖ ≤ C * ∏ j, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)

theorem late_periods {c : ℕ → ℕ}
    (hl : LateLimits R c) (hr : ReadingBounds R c) :
    ∃ p, StrictMono p ∧ Both (correlations R) p c := by
  obtain ⟨B,hB,hb⟩ := label_span
  letI := hB.to_subtype
  apply periods B (separate_corr R) hb
  intro k V p
  obtain ⟨ρ,ε,hε,hp⟩ := slab_implies p
  obtain ⟨C,s,hs⟩ := hr k (fun j => V j) ρ ε hε
  have ht := hl k (fun j => V j) p
  refine ⟨ht,C,s,?_⟩
  filter_upwards [hs,ht] with i hi he
  exact fun f hf => hi f (hp f hf) _ (he f hf)

theorem compactness_late (h : LateBounds R)
    (ha : ∀ c, StrictMono c → LateLimits R c → ReadingBounds R c) :
    Nonempty (Selection R) := by
  obtain ⟨c,hc,hl⟩ := choose_late R h
  obtain ⟨p,hp,he⟩ := late_periods R hl (ha c hc hl)
  exact selected R p c hp hc he

#print axioms XuGap.CommonOS.ReadingBounds
#print axioms XuGap.CommonOS.late_periods
#print axioms XuGap.CommonOS.compactness_late

end XuGap.CommonOS
