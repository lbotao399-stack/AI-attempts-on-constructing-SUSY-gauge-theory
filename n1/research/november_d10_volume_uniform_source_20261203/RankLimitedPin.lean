import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Nat
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RankLimitedPin

section Linear

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]

/-- Dimension loss on a subspace after imposing a rank-limited linear constraint. -/
theorem intersection_dimension (S : Submodule K V) (P : V →ₗ[K] W) :
    Module.finrank K S ≤ Module.finrank K (S ⊓ P.ker : Submodule K V)
      + Module.finrank K P.range := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq S P.ker
  have ht := Submodule.finrank_le (S ⊔ P.ker)
  have hr := LinearMap.finrank_range_add_finrank_ker P
  omega

/-- A constraint of rank less than the tested subspace cannot remove it. -/
theorem nonzero_kernel_intersection (S : Submodule K V) (P : V →ₗ[K] W)
    (h : Module.finrank K P.range < Module.finrank K S) :
    ∃ v : V, v ∈ S ∧ v ≠ 0 ∧ P v = 0 := by
  let T := S ⊓ P.ker
  have hi := intersection_dimension S P
  have hp : 0 < Module.finrank K T := by
    change 0 < Module.finrank K (S ⊓ P.ker : Submodule K V)
    omega
  let _ : Nontrivial T := Module.nontrivial_of_finrank_pos hp
  obtain ⟨v, hv⟩ := exists_ne (0 : T)
  exact ⟨v, (Submodule.mem_inf.mp v.property).1,
    fun he => hv (Submodule.coe_eq_zero.mp he),
    LinearMap.mem_ker.mp (Submodule.mem_inf.mp v.property).2⟩

/-- A negative form on S remains negative on the common kernel.
The maximal-negative-subspace property of a second form is a hypothesis. -/
theorem negative_dimension_after_rank (S : Submodule K V) (P : V →ₗ[K] W)
    (A B : V → ℝ) (nB : ℕ)
    (hneg : ∀ v ∈ S, v ≠ 0 → A v < 0)
    (heq : ∀ v, P v = 0 → B v = A v)
    (hmax : ∀ T : Submodule K V,
      (∀ v ∈ T, v ≠ 0 → B v < 0) → Module.finrank K T ≤ nB) :
    Module.finrank K S ≤ nB + Module.finrank K P.range := by
  have ht : ∀ v ∈ S ⊓ P.ker, v ≠ 0 → B v < 0 := by
    intro v hv hzero
    rw [heq v (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hv).2)]
    exact hneg v (Submodule.mem_inf.mp hv).1 hzero
  have hc := hmax (S ⊓ P.ker) ht
  have hi := intersection_dimension S P
  omega

/-- Two-sided inertia change bound from the Hermitian maximal-negative-space receipts. -/
theorem rank_inertia (SA SB : Submodule K V) (P : V →ₗ[K] W)
    (A B : V → ℝ)
    (ha : ∀ v ∈ SA, v ≠ 0 → A v < 0)
    (hb : ∀ v ∈ SB, v ≠ 0 → B v < 0)
    (hmaxA : ∀ T : Submodule K V,
      (∀ v ∈ T, v ≠ 0 → A v < 0) → Module.finrank K T ≤ Module.finrank K SA)
    (hmaxB : ∀ T : Submodule K V,
      (∀ v ∈ T, v ≠ 0 → B v < 0) → Module.finrank K T ≤ Module.finrank K SB)
    (heq : ∀ v, P v = 0 → B v = A v) :
    Module.finrank K SA ≤ Module.finrank K SB + Module.finrank K P.range ∧
    Module.finrank K SB ≤ Module.finrank K SA + Module.finrank K P.range := by
  constructor
  · exact negative_dimension_after_rank SA P A B (Module.finrank K SB) ha heq hmaxB
  · exact negative_dimension_after_rank SB P B A (Module.finrank K SA) hb
      (fun v hv => (heq v hv).symm) hmaxA

end Linear

/-- Inertia windows with an index difference greater than twice the rank are disjoint. -/
theorem disjoint_inertia (base q n0 n1 : ℕ)
    (h0 : n0 ≤ base+q) (h1 : base+2*(q+1) ≤ n1+q) : n0 < n1 := by omega

/-- A continuous natural-valued count is constant on the real path interval. -/
theorem continuous_count_constant (f : ℝ → ℕ)
    (h : ContinuousOn f (Set.Icc 0 1)) : f 0 = f 1 := by
  have hc : IsPreconnected (f '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image f h
  exact hc.subsingleton (Set.mem_image_of_mem f (Set.left_mem_Icc.mpr zero_le_one))
    (Set.mem_image_of_mem f (Set.right_mem_Icc.mpr zero_le_one))

/-- Leaving distinct inertia windows forces a singular point if the no-zero
path has continuous inertia. The actual spectral-continuity receipt is analytical. -/
theorem singular_path (f : ℝ → ℕ) (singular : ℝ → Prop)
    (hcont : (∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ singular t) →
       ContinuousOn f (Set.Icc 0 1))
    (hne : f 0 ≠ f 1) : ∃ t ∈ Set.Icc (0 : ℝ) 1, singular t := by
  by_contra hn
  have hno : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ singular t := by
    intro t ht hs
    exact hn ⟨t,ht,hs⟩
  exact hne (continuous_count_constant f (hcont hno))

/-- Conservative momentum box upper bound after the elementary cosine estimate. -/
theorem momentum_box (N d k a b c e : ℝ)
    (hN : 0 < N) (h : 256*k^2 ≤ N^2*d)
    (ha : a^2 ≤ k^2) (hb : b^2 ≤ k^2) (hc : c^2 ≤ k^2) (he : e^2 ≤ k^2) :
    32*(a^2+b^2+c^2+e^2)/N^2 ≤ d/2 := by
  have hn : 0 < N^2 := by positivity
  apply (div_le_iff₀ hn).mpr
  nlinarith only [h,ha,hb,hc,he]

theorem count_exceeds_pin (k M : ℕ) (hM : 0 < M) (h : M ≤ k) :
    12*M^4 < 8*(2*k+1)^4 := by
  have h1 : M^4 ≤ k^4 := Nat.pow_le_pow_left h 4
  have h2 : (2*k)^4 ≤ (2*k+1)^4 := Nat.pow_le_pow_left (by omega) 4
  have hp : 0 < M^4 := pow_pos hM _
  nlinarith only [h1,h2,hp]

/-- Necessary retained fraction from the constant-on-complement Rayleigh upper bound. -/
theorem coordinate_fraction (V r d lam : ℝ)
    (hV : 0 < V-r)
    (hgap : d < lam) (htr : lam ≤ 4*r/(V-r)) :
    d*V < (4+d)*r := by
  have h1 := (lt_div_iff₀ hV).mp (hgap.trans_le htr)
  linarith

theorem stronger_coordinate_fraction (V r d lam : ℝ)
    (hV : 0 < V-r) (hgap : 2*d ≤ lam)
    (htr : lam ≤ 4*r/(V-r)) :
    d*V ≤ (2+d)*r := by
  have h1 := (le_div_iff₀ hV).mp (hgap.trans htr)
  linarith

#print axioms intersection_dimension
#print axioms nonzero_kernel_intersection
#print axioms negative_dimension_after_rank
#print axioms rank_inertia
#print axioms disjoint_inertia
#print axioms continuous_count_constant
#print axioms singular_path
#print axioms momentum_box
#print axioms count_exceeds_pin
#print axioms coordinate_fraction
#print axioms stronger_coordinate_fraction

end RankLimitedPin
