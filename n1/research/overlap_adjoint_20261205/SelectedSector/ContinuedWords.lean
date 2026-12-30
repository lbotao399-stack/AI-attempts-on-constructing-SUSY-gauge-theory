import SelectedSector.Continuation
import SelectedSector.PrimaryWords
import SelectedSector.FiniteTail

/-! The scalar finite-word criterion now takes only the ordered
Euclidean probes of the original heat family. No probe makes a
choice of central label or fitted operator. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}

theorem prepend_nonempty (p : Filter D) [p.NeBot] : ((atTop:Filter ℕ).curry p).NeBot := by
  refine ⟨fun he => ?_⟩
  have hf : ∀ᶠ _ in (atTop:Filter ℕ).curry p, False := by rw [he]; simp
  obtain ⟨_,hp⟩ := (eventually_curry_iff.mp hf).exists
  exact hp.exists.choose_spec

theorem refine_nonempty (p : Filter D) [p.NeBot] : (refinePeriod p).NeBot := by
  haveI := prepend_nonempty p
  haveI := prepend_nonempty ((atTop:Filter ℕ).curry p)
  haveI := prepend_nonempty ((atTop:Filter ℕ).curry ((atTop:Filter ℕ).curry p))
  unfold refinePeriod
  exact prepend_nonempty ((atTop:Filter ℕ).curry ((atTop:Filter ℕ).curry ((atTop:Filter ℕ).curry p)))

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H]
variable {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀] {D₀ : Variations S V₀}
    {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    (R : Primary D₀ W L J) [Countable J]
variable {f : D → K → List (Insert (Bool × W)) → ℂ}

def Primary.continued (f : D → K → List (Insert (Bool × W)) → ℂ)
    (a : Refinement D) (t : K) (w : List (ActualGroundAtom R.fields)) :=
  continueWord f a t (w.map fun i => ⟨i.i,i.f,i.compact⟩)

theorem Primary.wordLimits (u : pointData R.M R.Ω p c f) :
    WordLimits R.fields (refinePeriod p) (refineCut c) (R.continued f) := by
  intro w
  let l : List (Insert (Bool × W)) := w.map fun i => ⟨i.i,i.f,i.compact⟩
  have eq : l.map R.mark = w := by
    unfold l
    rw [List.map_map]
    exact List.map_id w
  have e := u.realTime R.M R.Ω l
  rw [← R.word l,eq] at e
  exact e

theorem Primary.finite_iff [p.NeBot] [∀ d, (c d).NeBot]
    (u : pointData R.M R.Ω p c f)
    {x : Spatial} {q : Lists R.fields} {w : ℝ → W} {A : EnergyPair.Probes S}
    (v : represents R.fields q A) :
    FiniteTail R.fields (refinePeriod p) (refineCut c) (R.continued f) R.roster x q w ↔
      CommonEstimate R.fields x A w := by
  letI := refine_nonempty p
  letI : ∀ a, (refineCut c a).NeBot := fun a => inferInstanceAs (c a.2.2.2.2).NeBot
  exact (R.wordLimits u).tail_iff R.roster R.roster_dense R.translates R.ground v

#print axioms XuGap.SelectedSector.prepend_nonempty
#print axioms XuGap.SelectedSector.refine_nonempty
#print axioms XuGap.SelectedSector.Primary.continued
#print axioms XuGap.SelectedSector.Primary.wordLimits
#print axioms XuGap.SelectedSector.Primary.finite_iff
end XuGap.SelectedSector
