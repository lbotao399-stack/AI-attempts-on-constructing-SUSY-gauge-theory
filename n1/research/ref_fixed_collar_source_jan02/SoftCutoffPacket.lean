import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option linter.unusedSectionVars false
open scoped BigOperators
namespace SoftCutoffPacket

variable {Site Face M : Type*} [DecidableEq Site] [Fintype Face] [DecidableEq Face] [CommMonoid M]

/-- A packet owns the complete touched set, rather than a chosen plaquette anchor. -/
def ownedFaces (touch : Face → Finset Site) (packet : Finset Site) : Finset Face :=
  Finset.univ.filter fun p => touch p ⊆ packet

/-- A product of local cutoffs can be charged to the old disjoint compulsory
packets with no extra factor or division, even at zero cutoff weights. Only
nonunit factors need a packet. Plaquette-touch sets must be nonempty. -/
theorem factor_cutoff
    (packets : Finset (Finset Site)) (touch : Face → Finset Site)
    (weight : Face → M) (ht : ∀ p, (touch p).Nonempty)
    (hp : (↑packets : Set (Finset Site)).PairwiseDisjoint id)
    (hw : ∀ p, weight p ≠ 1 → ∃ A ∈ packets, touch p ⊆ A) :
    (∏ A ∈ packets, ∏ p ∈ ownedFaces touch A, weight p) = ∏ p, weight p := by
  classical
  have hd : (↑packets : Set (Finset Site)).PairwiseDisjoint (ownedFaces touch) := by
    intro A hA B hB hAB
    refine Finset.disjoint_left.mpr ?_
    intro p hpa hpb
    obtain ⟨x, hx⟩ := ht p
    have hta : touch p ⊆ A := (Finset.mem_filter.mp hpa).2
    have htb : touch p ⊆ B := (Finset.mem_filter.mp hpb).2
    exact Finset.disjoint_left.mp (hp hA hB hAB) (hta hx) (htb hx)
  rw [← Finset.prod_biUnion hd]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro p _ hnot
  by_contra hn
  obtain ⟨A,hA,hsub⟩ := hw p hn
  exact hnot (Finset.mem_biUnion.mpr ⟨A,hA,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub⟩⟩)

/-- Every factor in the nonzero finite product has the supported property.
No inference from a zero-weight field is made. -/
theorem product_support {R : Type*} [CommMonoidWithZero R]
    (weight : Face → R) (good : Face → Prop)
    (hc : ∀ p, weight p ≠ 0 → good p)
    (hn : (∏ p, weight p) ≠ 0) : ∀ p, good p := by
  intro p
  apply hc
  intro hp
  exact hn (Finset.prod_eq_zero (Finset.mem_univ p) hp)

/-- A weighted source read may use either raw or repaired fields when
both coincide on the nonzero support, without dividing by the weight. -/
theorem weighted_read_eq {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (w : R) (raw repaired : V) (h : w ≠ 0 → raw = repaired) :
    w • raw = w • repaired := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [h hw]

/-- A frozen scalar in the unit interval preserves every derivative
price in the native real-direction source norm. -/
theorem frozen_derivative_price {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (f : E → V) (x : E)
    (j : ℕ) (v : Fin j → E) (bound : ℝ) (hf : ContDiffAt ℝ j f x)
    (hb : ‖iteratedFDeriv ℝ j f x v‖ ≤ bound) :
    ‖iteratedFDeriv ℝ j (fun u => r • f u) x v‖ ≤ bound := by
  change ‖iteratedFDeriv ℝ j (r • f) x v‖ ≤ bound
  rw [iteratedFDeriv_const_smul_apply hf]
  change ‖r • (iteratedFDeriv ℝ j f x v)‖ ≤ bound
  rw [norm_smul, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hb

#print axioms factor_cutoff
#print axioms product_support
#print axioms weighted_read_eq
#print axioms frozen_derivative_price
end SoftCutoffPacket
