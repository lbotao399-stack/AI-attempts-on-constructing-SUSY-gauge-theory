import NullTwist.RawLevels
import NullTwist.Kernel

/-! Exact criterion within an exterior equivalence class. The test lives on the given map. Only the witness for raw matching changes representative. -/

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

variable {tr : Trajectory} {R S : Renormalization tr} {G : Set Label}

def exteriorTest (R : Renormalization tr) (G : Set Label) : Prop :=
  onSeeds R G (tails tr)

theorem Equivalent.descend (e : Equivalent S R) (s : exteriorTest S G) :
    exteriorTest R G := by
  intro W w z hz
  have p := tails_all (e (project z W))
  have a := tails_turn _ p
  have b := (tails tr).smul_mem z p
  rw [map_sub] at a
  rw [smul_sub] at b
  convert (tails tr).add_mem ((tails tr).sub_mem (s W w z hz) a) b using 1
  abel

theorem exteriorTest.realize (h : exteriorTest R G) (g : Submodule.span ℂ G = ⊤) :
    ∃ S, Equivalent S R ∧ onLevels S ∧
      ∀ V, eventuallyRaw (fam S V) (fam (projectMap R) V) := by
  obtain ⟨S,e,p⟩ := patch ((average_modulo tails_turn g).mp h)
  exact ⟨S,e,to_levels p (aligned_project _),p⟩

theorem exterior_iff (g : Submodule.span ℂ G = ⊤) :
    exteriorTest R G ↔ ∃ S, Equivalent S R ∧ ∀ W ∈ G, Late S {W} := by
  constructor
  · intro h
    obtain ⟨S,e,u,_⟩ := h.realize g
    exact ⟨S,e,u.each G⟩
  · rintro ⟨S,e,u⟩
    exact e.descend (from_each u)

theorem level_iff (g : Submodule.span ℂ G = ⊤) :
    exteriorTest R G ↔ ∃ S, Equivalent S R ∧ onLevels S := by
  constructor
  · intro h
    obtain ⟨S,e,u,_⟩ := h.realize g
    exact ⟨S,e,u⟩
  · rintro ⟨S,e,u⟩
    exact (exterior_iff g).mpr ⟨S,e,u.each _⟩


theorem tails_le (A : Submodule ℂ Fam) : tails tr ≤ radical tr A := by
  classical
  intro F h
  let Z : Fam := fun i N => if F ∈ kernelAt tr i N then F i N else 0
  have a : same tr Z 0 := by
    intro i N γ U x
    simp only [Z,Pi.zero_apply,Finsupp.zero_apply,map_zero]
    split
    next e => exact e γ U x
    next => simp
  have b : F - Z ∈ radical tr A := by
    apply late_null
    filter_upwards [h] with i hi
    filter_upwards [hi] with N hn
    simp only [Pi.sub_apply,Z,if_pos hn,sub_self]
  simpa only [sub_add_cancel] using (radical tr A).add_mem b (invisible_slot a A)

theorem exteriorTest.separated (h : exteriorTest R G) (A : Submodule ℂ Fam) :
    compatible R G A :=
  fun W w z hz => tails_le A (h W w z hz)

end NullTwist

#print axioms NullTwist.Equivalent.descend
#print axioms NullTwist.exteriorTest.realize
#print axioms NullTwist.exterior_iff
#print axioms NullTwist.level_iff
#print axioms NullTwist.tails_le
#print axioms NullTwist.exteriorTest.separated
