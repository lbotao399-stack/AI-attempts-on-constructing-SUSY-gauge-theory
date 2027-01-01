import SectorGap.Match
import SectorGap.ResidualTests

/-!
# Projected Wilson comparisons on the actual continuum chart

There is no new finite-part convention. The equivalence quantifies
over all linear extensions of the ordinary limit. The original
application will still use the particular convention in the
GoT short-distance data.
-/

noncomputable section
open Filter Topology GoT GoT.Ward XuGap

namespace SectorGap.Continuum

variable {T : Theory} (A : Continuum T) {I : Type} (P : Separated I (Lab T))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (O : WilsonTable E (Lab T))

def compare_rest (s : Splitting A.acting) (K : Finset I) : Prop :=
  ∀ i ∈ K, Tendsto (fun t =>
    P.eval i (s.rest (O.value A.M.s A.M.s (1,0) t - A.average t))) atTop (𝓝 0)

def residual : Prop :=
  ∃ (s : Splitting A.acting) (K : Finset I),
    K.card ≤ O.n + A.W.Φ.n ∧ Modes.Detected P (A.table O) A.word s K ∧ A.compare_rest P O s K

theorem prepare :
    ∃ (s : Splitting A.acting) (K : Finset I),
      K.card ≤ O.n + A.W.Φ.n ∧ Modes.Detected P (A.table O) A.word s K := by
  obtain ⟨s⟩ := Splitting.exists_lift A.acting
  exact ⟨s,Modes.choose_tests P (A.table O) A.word s⟩

theorem at_tests (s : Splitting A.acting) {K : Finset I}
    (k : Modes.Detected P (A.table O) A.word s K) :
    A.compare_rest P O s K ↔ Modes.Exact (A.table O) A.word A.acting := by
  rw [Modes.exact_iff P (A.table O) A.word s k]
  have law (i : I) : (fun t => P.eval i (s.rest (O.value A.M.s A.M.s (1,0) t - A.average t)))
      =ᶠ[atTop] (fun t => P.eval i (s.rest ((A.table O).sample t - A.word.sample t))) := by
    filter_upwards [A.W.word] with t h
    rw [show A.word.sample t = A.average t from h]
    rfl
  exact ⟨fun h i hi => (h i hi).congr' (law i),fun h i hi => (h i hi).congr' (law i).symm⟩

theorem residual_iff :
    A.residual P O ↔ Modes.Exact (A.table O) A.word A.acting := by
  constructor
  · rintro ⟨s,K,_,k,t⟩
    exact (A.at_tests P O s k).mp t
  · intro h
    obtain ⟨s,K,a,k⟩ := A.prepare P O
    exact ⟨s,K,a,k,(A.at_tests P O s k).mpr h⟩

theorem all_parts :
    A.residual P O ↔
      ∀ L : FinitePart, ∃ Y, A.acting Y = O.collision L A.M.s - A.W.Φ.part L () :=
  A.residual_iff P O

theorem of_comparison {D : Modes (Lab T)} {K : Finset I}
    (k : A.adequate P O D K) (t : A.comparison P O D K) : A.residual P O :=
  (A.all_parts P O).mpr fun L => ⟨D.part L,(A.matched P O D k t L).symm⟩

theorem supply (h : A.residual P O) :
    ∃ (D : Modes (Lab T)) (K : Finset I), D.n = O.n + A.W.Φ.n ∧
      K.card ≤ O.n + A.W.Φ.n + D.n ∧ A.adequate P O D K ∧ A.comparison P O D K := by
  obtain ⟨s,K,_,k,t⟩ := h
  have q := (A.at_tests P O s k).mp t
  let D := (A.table O).repair A.word s
  obtain ⟨J,b,r⟩ := A.finite P O D
  refine ⟨D,J,rfl,b,r,fun i _ => ?_⟩
  refine (Modes.repaired (A.table O) A.word s q (P.eval i)).congr' ?_
  filter_upwards [A.W.word] with u w
  rw [show A.word.sample u = A.average u from w]
  rfl

end SectorGap.Continuum

#print axioms SectorGap.Continuum.prepare
#print axioms SectorGap.Continuum.at_tests
#print axioms SectorGap.Continuum.residual_iff
#print axioms SectorGap.Continuum.all_parts
#print axioms SectorGap.Continuum.of_comparison
#print axioms SectorGap.Continuum.supply
