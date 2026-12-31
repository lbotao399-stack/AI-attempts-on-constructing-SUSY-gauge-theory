import MagneticVacuum.Signal
import MagneticVacuum.Functional

/-! Localize the implication in LatticeDag.Xi.xi_of_lower to a single choice of both axes.
If the ring constant vanishes, the same inner refinement kills every separated pair. -/

noncomputable section
open scoped Topology SchwartzMap InnerProductSpace
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.FieldNodes
namespace MagneticVacuum

variable {P : Programme}

/-- The ring assertion only at the selection used in the construction. -/
def NonzeroAt (P : Programme) (s : Selection P.R) : Prop :=
  EnergyZero (P.limit s).T →
    ∀ (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ), LatticeGap.RingAt (P.limit s).T S ξ → ξ ≠ 0

theorem xi_chosen (X : Auxiliary P) (tie : P.Tie)
    (clauses : ∀ s, EnergyZero (P.limit s).T → LabelClauses (P.limit s).T ∧ Operators (P.limit s).T)
    (s : Selection P.R) (signal : Detect X s.p s.c)
    (u16 : PeriodicFunctionalTiny X) (u17 : AuxiliaryTransfer)
    (plus : ∃ V, PlusExact X V ∧ ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∃ z : ℂ, (P.limit s).read V = z • (P.limit s).T.φ)
    (sym : EuclideanSymmetry P) (two : TwoPointIsXi) : NonzeroAt P s := by
  rintro e0 S ξ hS rfl
  obtain ⟨hl, ho⟩ := clauses s e0
  obtain ⟨q, e, ω, ν, r, hq, he, hω, hν, rules, per, r0, rlim, common⟩ := u16 s e0
  obtain ⟨ch, hch⟩ := sym s e0
  have vac := hch q e ω hq he hω
  have a := two _ hl ho ω (euclideanOf tie s hq he hω) vac.centered S 0 hS
  apply signal q e hq he
  intro f g sep
  have b := u17 _ hl ho ω ν ch X.d r X.d_pos r0 rlim vac rules per common 0 a f g sep
  obtain ⟨V, exact', hz⟩ := plus
  obtain ⟨z, hV⟩ := hz s e0
  have value : ν [((P.limit s).read V, f), ((P.limit s).read V, g)] = 0 := by
    rw [hV]
    have s1 := rules.smul [] [(z • (P.limit s).T.φ, g)] (P.limit s).T.φ z f sep
    have s2 := rules.smul [((P.limit s).T.φ, f)] [] (P.limit s).T.φ z g sep
    simp only [List.nil_append, List.singleton_append] at s1 s2
    rw [s1, s2, b]
    simp
  have small := tiny_of_iterLim (hν [(V, f), (V, g)] sep)
  simp only [List.map_cons, List.map_nil, value, sub_zero, ← pair_of_exact exact'] at small
  exact small

end MagneticVacuum

#print axioms MagneticVacuum.xi_chosen
