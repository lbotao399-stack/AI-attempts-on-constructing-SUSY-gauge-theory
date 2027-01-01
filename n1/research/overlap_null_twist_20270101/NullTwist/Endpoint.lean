import NullTwist.Uniform
import NullTwist.Restore
import NullTwist.Represented

/-! The two raw tests agree on a given map. The exterior test is strictly weaker on that map and exactly characterizes the possibility of repairing the representative. The separated test alone already supplies the charge leaf. -/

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

variable {tr : Trajectory} {G : Set Label} {R S : Renormalization tr}

theorem Equivalent.reverse (h : Equivalent S R) : Equivalent R S :=
  fun V i N γ U x => (h V i N γ U x).symm

theorem strict_exterior (R : Renormalization tr) :
    ∃ S, Equivalent S (projectMap R) ∧
      (∀ V, fam S (lpar V) = fpar (fam S V)) ∧
      (∀ G, exteriorTest S G) ∧ ¬ (∀ W ∈ homogeneous, Late S {W}) := by
  obtain ⟨S,e,p,_,u⟩ := representative (aligned_project R)
  exact ⟨S,e,p,fun G => e.reverse.descend
    (from_each fun W _ => (aligned_project R).late {W}),fun h => u (h seed (Or.inl seed_parity))⟩

theorem same_representatives (h : exteriorTest R G) (g : Submodule.span ℂ G = ⊤)
    (s : seed ∈ G) :
    (∃ S, Equivalent S R ∧ onLevels S) ∧
    ∃ T, Equivalent T R ∧ exteriorTest T G ∧ ¬ (∀ W ∈ G, Late T {W}) := by
  obtain ⟨T,e,f⟩ := companion R
  exact ⟨(level_iff g).mp h,T,e,e.reverse.descend h,fun t => f (t seed s)⟩

open LatticeOpen LatticeDag.Construct LatticeDag.Split
open LatticeDag.NameList
variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
    {n : Names} {o v : Ordered.Fields P} {X : LatticeGap.Xi.Auxiliary P}


theorem zero_boundary (r : OneMap.Renorm X D) (m : Massless P D o)
    (h : exteriorTest o.R0 D.G)
    (rest : ChargeTwo P D.G (zeroWords o) → CharacterZero P op D X n o) :
    (∃ v, Preserves v o ∧ Massless P D v ∧ CharacterZero P op D X n v ∧ onLevels v.R0) ∧
    ∃ w, Preserves w o ∧ Massless P D w ∧ CharacterZero P op D X n w ∧
      exteriorTest w.R0 D.G ∧ ¬ (∀ W ∈ D.G, Late w.R0 {W}) := by
  obtain ⟨w,e,p,b,t⟩ := zero_companion (rest (exterior_charge h)) r m
  exact ⟨(restore_zero r m rest).mp h,w,e,p,b,e.zero.reverse.descend h,t⟩

theorem open_boundary (r : OneMap.Renorm X D)
    (h : exteriorTest o.R0 D.G)
    (rest : ChargeTwo P D.G (zeroWords o) → CharacterOpen P op D X n o) :
    (∃ v, Preserves v o ∧ v.R = o.R ∧ CharacterOpen P op D X n v ∧ onLevels v.R0) ∧
    ∃ w, Preserves w o ∧ w.R = o.R ∧ CharacterOpen P op D X n w ∧
      exteriorTest w.R0 D.G ∧ ¬ (∀ W ∈ D.G, Late w.R0 {W}) := by
  obtain ⟨w,e,p,b,t⟩ := open_companion (rest (exterior_charge h)) r
  exact ⟨(restore_open r rest).mp h,w,e,p,b,e.zero.reverse.descend h,t⟩

end NullTwist

#print axioms NullTwist.Equivalent.reverse
#print axioms NullTwist.strict_exterior
#print axioms NullTwist.same_representatives
#print axioms NullTwist.zero_boundary
#print axioms NullTwist.open_boundary
