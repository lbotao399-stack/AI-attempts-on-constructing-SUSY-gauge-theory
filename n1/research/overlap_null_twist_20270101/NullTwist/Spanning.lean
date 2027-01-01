import NullTwist.Tests

/-! The projected generators test equivariance modulo any linear space of errors. -/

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
    {A : Submodule ℂ Fam}

def onSeeds (R : Renormalization tr) (G : Set Label) (A : Submodule ℂ Fam) : Prop :=
  ∀ W ∈ G, ∀ z, Root z →
    familyQuarter (fam R (project z W)) - z • fam R (project z W) ∈ A

def equivariant (R : Renormalization tr) (A : Submodule ℂ Fam) : Prop :=
  ∀ V, familyQuarter (fam R V) - fam R (lQuarter V) ∈ A

theorem equivariant.on_generators (h : equivariant R A) (G : Set Label) :
    onSeeds R G A := by
  intro W _ z hz
  simpa only [eigen hz,map_smul] using h (project z W)

theorem onSeeds.full (h : onSeeds R G A) (g : Submodule.span ℂ G = ⊤) :
    equivariant R A := by
  let p := familyQuarter.comp (fam R) - (fam R).comp lQuarter
  have a : Submodule.span ℂ (seeds G) ≤ A.comap p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,V,hz,v,rfl⟩
    change familyQuarter (fam R (project z V)) - fam R (lQuarter (project z V)) ∈ A
    rw [eigen hz,map_smul]
    exact h _ v _ hz
  rw [seeds_span g] at a
  exact fun V => a (Submodule.mem_top : V ∈ (⊤ : Submodule ℂ Label))

theorem span_iff (g : Submodule.span ℂ G = ⊤) : onSeeds R G A ↔ equivariant R A :=
  ⟨fun h => h.full g,fun h => h.on_generators G⟩

end NullTwist

#print axioms NullTwist.equivariant.on_generators
#print axioms NullTwist.onSeeds.full
#print axioms NullTwist.span_iff
