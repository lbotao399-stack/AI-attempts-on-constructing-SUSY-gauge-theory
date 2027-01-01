import NullTwist.Data
import NullTwist.Distinct

/-! The earlier root data cannot force the raw identity on every choice of the ordered representatives. In the massless case change the two ordered fields together and keep their literal equality. -/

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

theorem companion {tr : Trajectory} (R : Renormalization tr) :
    ∃ S, Equivalent S R ∧ ¬ Late S {seed} := by
  by_cases h : Late R {seed}
  · obtain ⟨b,hb,_⟩ := functional
    obtain ⟨S,p⟩ := exists_shift R b
    refine ⟨S,p.same_at,?_⟩
    intro g
    obtain ⟨i,r,s⟩ := (h.and g).exists
    obtain ⟨N,⟨u,v⟩,e⟩ := ((r.and s).and (tr.a_lim.eventually (gt_mem_nhds zero_lt_one))).exists
    exact p.fails hb (mem_singleton _) i N e.le u v
  · exact ⟨R,(fun _ _ _ _ _ _ => rfl),h⟩

theorem open_companion (h : CharacterOpen P op D X n o) (r : OneMap.Renorm X D) :
    ∃ v, Preserves v o ∧ v.R = o.R ∧ CharacterOpen P op D X n v ∧
      ¬ (∀ W ∈ D.G, Late v.R0 {W}) := by
  obtain ⟨S,e,z⟩ := companion o.R0
  let v := {o with R0 := S}
  have p : Preserves v o := ⟨fun _ _ _ _ _ _ => rfl,e,rfl,rfl⟩
  have u : seed ∈ D.G := by rw [r.generators]; exact Or.inl seed_parity
  exact ⟨v,p,rfl,p.open_data h,fun m => z (m _ u)⟩

theorem zero_companion (h : CharacterZero P op D X n o) (r : OneMap.Renorm X D)
    (m : Massless P D o) :
    ∃ v, Preserves v o ∧ Massless P D v ∧ CharacterZero P op D X n v ∧
      ¬ (∀ W ∈ D.G, Late v.R0 {W}) := by
  obtain ⟨S,e,z⟩ := companion o.R0
  let v := {o with R := S, R0 := S}
  have t : Equivalent S o.R := by rw [m.ordered]; exact e
  have p : Preserves v o := ⟨t,e,rfl,rfl⟩
  have u : seed ∈ D.G := by rw [r.generators]; exact Or.inl seed_parity
  exact ⟨v,p,⟨m.mass,m.plain,rfl,m.scalar⟩,p.massless h,fun l => z (l _ u)⟩

end NullTwist

#print axioms NullTwist.companion
#print axioms NullTwist.open_companion
#print axioms NullTwist.zero_companion
