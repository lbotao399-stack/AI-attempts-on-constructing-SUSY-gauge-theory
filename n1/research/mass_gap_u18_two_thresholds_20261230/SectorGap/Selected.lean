import SectorGap.Projection
import SectorGap.Uniform

/-!
# One retained sector

Keep the pointwise lattice clauses when choosing a vacuum. The positive
number is inside the quantifier over the vacuum and outside the quantifier
over the vector. Extra sector information can be retained verbatim.
-/

noncomputable section

open scoped InnerProductSpace
open MeasureTheory Filter Set GoT LatticeGap

namespace SectorGap

/-- Record all the pointwise clauses on the very same index. -/
structure InSector (v : Vacua) (σ : Label → Label) (l : v.Λ) : Prop where
  good : Good (v.T l)
  onto : Function.Surjective (v.read l)
  dim : ∀ n, (v.T l).dim n = (Label.dim n).map (v.read l)
  star : ∀ V, (v.T l).star (v.read l V) = v.read l (σ V)
  null : ∀ n, Module.finrank ℂ ↥(LinearMap.ker (v.read l) ⊓ Label.dim n) ≤
    Module.finrank ℂ ↥(freeNull ⊓ Label.dim n)
  continues : ∀ (k : ℕ) (V : Fin k → Label),
    Continues (v.T l) (fun j => v.read l (V j)) (v.W l k V)
  visible : ∃ V ∈ Label.dim 6, v.read l V ≠ 0
  excited : ∃ w : (v.T l).U.smooth, w ≠ 0 ∧
    ⟪((v.T l).Ω : (v.T l).H), (w : (v.T l).H)⟫_ℂ = 0
  physical : ∃ m, PhysicalGap (v.T l) m

/-- An actual member of the common set is exhibited even when the sector
measure has no atoms. No infimum over the mass thresholds is taken. -/
def Selected (p : Theory → Prop) : Prop :=
  ∃ (tr : Trajectory) (R : Renormalization tr) (v : Vacua), IsLatticeLimit R v ∧
    ∃ (σ : Label → Label) (A : Set v.Λ), MeasurableSet A ∧ (∀ᵐ l ∂v.μ, l ∈ A) ∧
      A.Nonempty ∧ (∀ V, OnSet v A V) ∧ ∀ l ∈ A, InSector v σ l ∧ p (v.T l)

theorem retain {tr : Trajectory} {R : Renormalization tr} {v : Vacua}
    (h : IsLatticeLimit R v) {p : v.Λ → Prop} (hg : ∀ᵐ l ∂v.μ, Good (v.T l) ∧ p l) :
    ∃ (σ : Label → Label) (A : Set v.Λ), MeasurableSet A ∧ (∀ᵐ l ∂v.μ, l ∈ A) ∧
      A.Nonempty ∧ (∀ V, OnSet v A V) ∧ ∀ l ∈ A, InSector v σ l ∧ p l := by
  obtain ⟨σ, hs⟩ := h.star
  have a : ∀ᵐ l ∂v.μ, InSector v σ l ∧ p l := by
    filter_upwards [hg, h.onto, h.dim, hs, h.null, h.continues, null_strict h]
      with l ⟨g, e⟩ onto dim star null cont vis
    have w := g.wightman
    refine ⟨⟨g, onto, dim, star, null, cont, vis, ?_, ?_⟩, e⟩
    · obtain ⟨V, _, hv⟩ := vis
      exact exists_excited w g.no_number ⟨_, hv⟩
    · exact physical_gap_of_massGap w.spectrum w.vacuum_trans w.vacuum_norm g.gap
  obtain ⟨A, m, full, onA, b⟩ := common_set h a fun _ ha => ha.1.good.wightman.spectrum
  haveI := v.prob
  exact ⟨σ, A, m, full, full.exists, b, onA⟩

theorem select {p : Theory → Prop} {tr : Trajectory} {R : Renormalization tr}
    {v : Vacua} (h : IsLatticeLimit R v) (hg : ∀ᵐ l ∂v.μ, Good (v.T l) ∧ p (v.T l)) :
    Selected p :=
  ⟨tr, R, v, h, retain h (p := fun l => p (v.T l)) hg⟩

theorem selected_of_final (h : LatticeGap.Final) : Selected (fun _ => True) := by
  obtain ⟨_, _, _, limit, g⟩ := h
  exact select limit (g.mono fun _ e => ⟨e, trivial⟩)

theorem Selected.final {p : Theory → Prop} (h : Selected p) : LatticeGap.Final := by
  obtain ⟨tr, R, v, lim, _, _, _, full, _, _, sec⟩ := h
  exact ⟨tr, R, v, lim, full.mono fun l hl => (sec l hl).1.good⟩

end SectorGap

#print axioms SectorGap.retain
#print axioms SectorGap.select
#print axioms SectorGap.selected_of_final
#print axioms SectorGap.Selected.final
