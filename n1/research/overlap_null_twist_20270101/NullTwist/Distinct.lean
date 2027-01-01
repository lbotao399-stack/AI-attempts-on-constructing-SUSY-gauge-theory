import NullTwist.Readings
import NullTwist.Mismatch
import NullTwist.LateFields

/-! Strict separation at the level of the chosen renormalization. Each comparison uses one and the same map for every word and every size. -/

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

variable {tr : Trajectory} {R : Renormalization tr} {G : Set Label}

theorem representative (a : Aligned R) :
    ∃ S : Renormalization tr, Equivalent S R ∧
      (∀ V, fam S (lpar V) = fpar (fam S V)) ∧
      (∀ G A, compatible S G A) ∧ ¬Late S {seed} := by
  obtain ⟨b,hb,e⟩ := functional
  obtain ⟨S,h⟩ := exists_shift R b
  exact ⟨S,h.same_at,h.parity a e,h.compatible_all a,h.never hb a (mem_singleton _)⟩

theorem strictly_weaker (R : Renormalization tr) (A : Submodule ℂ Fam) :
    (∀ S : Renormalization tr, (∀ W ∈ homogeneous, Late S {W}) → compatible S homogeneous A) ∧
    ∃ S : Renormalization tr, Equivalent S (projectMap R) ∧
      (∀ V, fam S (lpar V) = fpar (fam S V)) ∧
      compatible S homogeneous A ∧ ¬(∀ W ∈ homogeneous, Late S {W}) := by
  obtain ⟨S,e,p,h,s⟩ := representative (aligned_project R)
  exact ⟨fun _ g => of_each g A,S,e,p,h _ _,fun g => s (g _ (Or.inl seed_parity))⟩

theorem charge_without_matching {P : Programme} (o : Ordered.Fields P) (a : Aligned o.R0)
    (g : seed ∈ G) :
    ∃ v : Ordered.Fields P, Equivalent v.R0 o.R0 ∧ v.R = o.R ∧ v.z = o.z ∧ v.z0 = o.z0 ∧
      zeroWords v = zeroWords o ∧ ChargeTwo P G (zeroWords v) ∧
      ¬(∀ W ∈ G, Late v.R0 {W}) := by
  obtain ⟨S,e,_,h,s⟩ := representative a
  let v := {o with R0 := S}
  exact ⟨v,e,rfl,rfl,rfl,e.zero.ordered_corr,
    charge (o := v) (h G ⊤) (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top),
    fun m => s (m _ g)⟩

end NullTwist

#print axioms NullTwist.representative
#print axioms NullTwist.strictly_weaker
#print axioms NullTwist.charge_without_matching
