import D10Rank
import D10Stability
import D10Spectral

/-! A norm-continuous Hermitian family on any preconnected parameter space encounters
an operator with nonzero kernel whenever its endpoint negative indices differ. -/

open Filter Set
open scoped Topology
namespace D10Review

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {X : Type*} [TopologicalSpace X]

/-- A negative index can only increase near the given point. -/
theorem eventually_inertia_le (A : X → V →L[ℂ] V) (hA : Continuous A) (a : X) :
    ∀ᶠ b in 𝓝 a, inertia (A a).toLinearMap ≤ inertia (A b).toLinearMap := by
  obtain ⟨W, hW, hd⟩ := exists_negativeIndex_subspace fun x => (@inner ℂ V _ x (A a x)).re
  filter_upwards [eventually_strictly_negative_on A hA a W hW] with b hb
  calc
    inertia (A a).toLinearMap = Module.finrank ℂ W := hd.symm
    _ ≤ inertia (A b).toLinearMap := finrank_le_negativeIndex hb

/-- On the nonsingular Hermitian locus both signs together exhaust the dimension. Their
lower semicontinuity therefore forces each to be locally constant, regardless of multiplicities. -/
theorem inertia_isLocallyConstant_of_injective (A : X → V →L[ℂ] V) (hA : Continuous A)
    (hs : ∀ t, (A t).toLinearMap.IsSymmetric) (hi : ∀ t, Function.Injective (A t)) :
    IsLocallyConstant (fun t => inertia (A t).toLinearMap) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro a
  have hsum := inertia_add_inertia_neg_eq_of_injective (A a).toLinearMap (hs a) (hi a)
  filter_upwards [eventually_inertia_le A hA a, eventually_inertia_le (fun t => -A t) hA.neg a]
    with b hpos hneg
  change inertia (-(A a).toLinearMap) ≤ inertia (-(A b).toLinearMap) at hneg
  have hbound := inertia_add_inertia_neg_le (A b).toLinearMap
  omega

/-- Any continuous path (more generally, any preconnected parameter space) between unequal
negative indices of Hermitian endomorphisms contains an exact zero mode. -/
theorem zero_mode_of_inertia_ne [PreconnectedSpace X]
    (A : X → V →L[ℂ] V) (hA : Continuous A) (hs : ∀ t, (A t).toLinearMap.IsSymmetric)
    (a b : X) (hd : inertia (A a).toLinearMap ≠ inertia (A b).toLinearMap) :
    ∃ t : X, ∃ v : V, v ≠ 0 ∧ A t v = 0 := by
  classical
  by_contra! h
  have hi (t : X) : Function.Injective (A t) := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective (A t).toLinearMap)
    refine LinearMap.ker_eq_bot'.2 ?_
    intro v hv
    by_contra hv'
    exact h t v hv' hv
  exact hd ((inertia_isLocallyConstant_of_injective A hA hs hi).apply_eq_of_isPreconnected
    isPreconnected_univ (Set.mem_univ a) (Set.mem_univ b))

end D10Review

#print axioms D10Review.eventually_inertia_le
#print axioms D10Review.inertia_isLocallyConstant_of_injective
#print axioms D10Review.zero_mode_of_inertia_ne
