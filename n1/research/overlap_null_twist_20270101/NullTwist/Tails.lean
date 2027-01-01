import NullTwist.ExteriorAction
import NullTwist.LateFields

/-! The eventual exterior kernel. The order of the limits agrees with the ordered words. A finite-dimensional filtration level admits one common pair of bounds. -/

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

variable {tr : Trajectory}

def tails (tr : Trajectory) : Submodule ℂ Fam where
  carrier := {F | ∀ᶠ i in atTop, ∀ᶠ N in atTop, F ∈ kernelAt tr i N}
  zero_mem' := Eventually.of_forall fun _ => Eventually.of_forall fun _ => zero_mem _
  add_mem' := by
    intro F G h k
    filter_upwards [h,k] with i f g
    filter_upwards [f,g] with N a b
    exact add_mem a b
  smul_mem' := by
    intro c F h
    filter_upwards [h] with i f
    filter_upwards [f] with N a
    exact Submodule.smul_mem _ c a

theorem tails_turn : Stable (tails tr) := by
  intro F h
  filter_upwards [h] with i a
  filter_upwards [a] with N b
  exact kernel_turn _ _ _ b

theorem tails_all {F G : Fam} (h : same tr F G) : F - G ∈ tails tr :=
  Eventually.of_forall fun i => Eventually.of_forall fun N => (at_all tr F G).mp h i N

theorem tails_on_level (p : Label →ₗ[ℂ] Fam) (h : ∀ V, p V ∈ tails tr) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, Label.dim n ≤ (kernelAt tr i N).comap p := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ (Label.dim n))
  have a : ∀ᶠ i in atTop, ∀ v : ↥s, ∀ᶠ N in atTop, p v.val ∈ kernelAt tr i N :=
    eventually_all.mpr fun v => h v.val
  filter_upwards [a] with i b
  filter_upwards [eventually_all.mpr b] with N c
  rw [← hs]
  exact Submodule.span_le.mpr fun v hv => c ⟨v,hv⟩

end NullTwist

#print axioms NullTwist.tails_turn
#print axioms NullTwist.tails_all
#print axioms NullTwist.tails_on_level
