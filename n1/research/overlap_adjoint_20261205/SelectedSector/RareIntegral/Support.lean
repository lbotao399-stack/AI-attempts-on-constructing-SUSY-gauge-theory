import RareIntegral.Roster

/-! The original coefficient and every held cutoff survive in a contributing branch. Any selected representative forces its own large-coordinate event. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Guarded (Record remote picks branches edges fiber fresh)
open ProtectedIntegral (Plan Coefficient Form amplitude sample shield assemble bill)
open MovingIntegral (Input)
open Filter Topology MeasureTheory
open WickJets (priced)
open scoped ContDiff
variable {J T Seed : Type} {s : Finset J} {d N : ℕ} {R t : ℝ}
    (p : Plan s (Fin d)) (blocked : Seed → Finset T) (rows : Fin d → Record T J)
    (a : Coefficient p) (U : Input s) (v z : J → Fin 3 → ℝ)

variable {v z U} {b : picks rows} (h : selected p blocked rows a U v z R t b ≠ 0)

include h in
theorem survives (i : Fin d) :
    sample p a i U ≠ 0 ∧ shield p t i v ≠ 0 := by
  have e := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
  exact ⟨fun q => e (vanishing _ _ _ (Or.inl q)),fun q => e (vanishing _ _ _ (Or.inr q))⟩

include h in
theorem support (ht : 0 < t) (j : J) (hj : j ∈ s) :
    ∃ i, j ∈ p.uses i ∧ ‖v j‖ ≤ 2*p.width i*t := by
  obtain ⟨i,hi⟩ := p.cover j hj
  exact ⟨i,hi,ProtectedIntegral.inside (p.positive i) ht fun q =>
    (survives p blocked rows a h i).2 (Finset.prod_eq_zero hi q)⟩

include h in
theorem selector (i : Fin d) :
    (b i = none ↔ ¬ (remote blocked (rows i) ∧ p.kind i = .exponent)) := by
  have e := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
  constructor
  · intro q ok
    apply e
    simp only [q,branch,if_pos ok]
  intro ok
  cases q : b i with
  | none => rfl
  | some j => exact False.elim (e (by simp only [q,branch,if_neg ok]))

include h in
theorem incident (i : Fin d) (kind : p.kind i = .exponent) (raw : b i = none) :
    ∃ q, ∃ x ∈ (rows i).query, x ∈ blocked q :=
  Guarded.incident _ _ (fun remote => (selector p blocked rows a h i).mp raw ⟨remote,kind⟩)

variable [DecidableEq J]

include h in
theorem noise (j : J) (hj : j ∈ edges rows b) : rare R (z j) ≠ 1 := by
  obtain ⟨i,hi⟩ := (Guarded.mem_edges rows b j).mp hj
  have e := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
  generalize b i = r at hi e
  rcases r with _|(_|k) <;> simp [Guarded.representative] at hi
  subst j
  intro f
  apply e
  by_cases ok : remote blocked (rows i) ∧ p.kind i = .exponent
  · rw [branch,if_pos ok]
    simp [piece,guard,Guarded.share,f]
  rw [branch,if_neg ok]

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.survives
#print axioms XuGap.RareIntegral.support
#print axioms XuGap.RareIntegral.selector
#print axioms XuGap.RareIntegral.incident
#print axioms XuGap.RareIntegral.noise
