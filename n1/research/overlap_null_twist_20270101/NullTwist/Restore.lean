import NullTwist.Companion
import NullTwist.Criterion

/-! Supply the former charge leaf directly or transport the other data to a matching representative. Both implications retain the programme, auxiliary fields, trajectory, mass and chosen scalars. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

open LatticeOpen LatticeDag.Construct LatticeDag.Split
open LatticeDag.NameList
variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
    {n : Names} {o v : Ordered.Fields P} {X : LatticeGap.Xi.Auxiliary P}


theorem exterior_charge (h : exteriorTest o.R0 D.G) : ChargeTwo P D.G (zeroWords o) :=
  charge (o := o) (h.separated ⊤) (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)

theorem restore_open (r : OneMap.Renorm X D)
    (rest : ChargeTwo P D.G (zeroWords o) → CharacterOpen P op D X n o) :
    exteriorTest o.R0 D.G ↔
      ∃ v, Preserves v o ∧ v.R = o.R ∧ CharacterOpen P op D X n v ∧ onLevels v.R0 := by
  constructor
  · intro h
    obtain ⟨S,e,p⟩ := (level_iff r.conventions.span).mp h
    let v := {o with R0 := S}
    have a : Preserves v o := ⟨fun _ _ _ _ _ _ => rfl,e,rfl,rfl⟩
    exact ⟨v,a,rfl,a.open_data (rest (exterior_charge h)),p⟩
  · rintro ⟨v,e,_,_,p⟩
    exact (level_iff r.conventions.span).mpr ⟨v.R0,e.zero,p⟩

theorem restore_zero (r : OneMap.Renorm X D) (m : Massless P D o)
    (rest : ChargeTwo P D.G (zeroWords o) → CharacterZero P op D X n o) :
    exteriorTest o.R0 D.G ↔
      ∃ v, Preserves v o ∧ Massless P D v ∧ CharacterZero P op D X n v ∧ onLevels v.R0 := by
  constructor
  · intro h
    obtain ⟨S,e,p⟩ := (level_iff r.conventions.span).mp h
    let v := {o with R := S, R0 := S}
    have t : Equivalent S o.R := by rw [m.ordered]; exact e
    have a : Preserves v o := ⟨t,e,rfl,rfl⟩
    exact ⟨v,a,⟨m.mass,m.plain,rfl,m.scalar⟩,a.massless (rest (exterior_charge h)),p⟩
  · rintro ⟨v,e,_,_,p⟩
    exact (level_iff r.conventions.span).mpr ⟨v.R0,e.zero,p⟩

end NullTwist

#print axioms NullTwist.exterior_charge
#print axioms NullTwist.restore_open
#print axioms NullTwist.restore_zero
