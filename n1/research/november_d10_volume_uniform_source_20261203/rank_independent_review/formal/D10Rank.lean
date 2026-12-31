import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Find

/-!
Finite-dimensional variational inertia and a coarse-space pin.
Review for Issue 301, Wilson–Majorana route. The rank theorem below does not
assume a spectral gap, positivity of the pin, or injectivity of the coarse map.
-/

namespace D10Review

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Strict negativity off zero on a complex subspace. -/
def NegativeOn (f : V → ℝ) (W : Submodule ℂ V) : Prop :=
  ∀ x ∈ W, x ≠ 0 → f x < 0

variable [FiniteDimensional ℂ V]

/-- Variational negative index, the maximal dimension of a negative subspace. -/
noncomputable def negativeIndex (f : V → ℝ) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun d => ∃ W : Submodule ℂ V, NegativeOn f W ∧ Module.finrank ℂ W = d)
    (Module.finrank ℂ V)

theorem finrank_le_negativeIndex {f : V → ℝ} {W : Submodule ℂ V}
    (hW : NegativeOn f W) : Module.finrank ℂ W ≤ negativeIndex f := by
  classical
  unfold negativeIndex
  exact Nat.le_findGreatest W.finrank_le ⟨W, hW, rfl⟩

omit [FiniteDimensional ℂ V] in
theorem exists_negativeIndex_subspace (f : V → ℝ) :
    ∃ W : Submodule ℂ V, NegativeOn f W ∧ Module.finrank ℂ W = negativeIndex f := by
  classical
  unfold negativeIndex
  apply Nat.findGreatest_spec
    (P := fun d => ∃ W : Submodule ℂ V, NegativeOn f W ∧ Module.finrank ℂ W = d)
    (m := 0) (n := Module.finrank ℂ V) (Nat.zero_le _)
  exact ⟨⊥, fun x hx hne => False.elim (hne (by simpa using hx)), finrank_bot _ _⟩

/-- Negative inertia in its maximum-subspace form for a Hermitian operator.
The formula also defines an index for the real part of a general operator. -/
noncomputable def inertia (A : V →ₗ[ℂ] V) : ℕ :=
  negativeIndex fun x => (@inner ℂ V _ x (A x)).re

/-- A negative and a positive subspace intersect only in the zero vector. -/
theorem inertia_add_inertia_neg_le (A : V →ₗ[ℂ] V) :
    inertia A + inertia (-A) ≤ Module.finrank ℂ V := by
  obtain ⟨W, hW, hdimW⟩ := exists_negativeIndex_subspace fun x => (@inner ℂ V _ x (A x)).re
  obtain ⟨U, hU, hdimU⟩ := exists_negativeIndex_subspace fun x => (@inner ℂ V _ x ((-A) x)).re
  have hd : Disjoint W U := by
    rw [Submodule.disjoint_def]
    intro x hxW hxU
    by_contra hx
    have hneg := hW x hxW hx
    have hpos := hU x hxU hx
    simp only [LinearMap.neg_apply, inner_neg_right, Complex.neg_re] at hpos
    exact (not_lt_of_ge (le_of_lt hneg)) (neg_lt_zero.mp hpos)
  unfold inertia
  rw [← hdimW, ← hdimU]
  exact Submodule.finrank_add_finrank_le_of_disjoint hd

/-- Intersecting a test space with a kernel loses at most the rank. -/
theorem finrank_le_finrank_inf_ker_add_rank (W : Submodule ℂ V) (P : V →ₗ[ℂ] V) :
    Module.finrank ℂ W ≤ Module.finrank ℂ ↥(W ⊓ LinearMap.ker P) +
      Module.finrank ℂ (LinearMap.range P) := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker P)
  have hamb := (W ⊔ LinearMap.ker P).finrank_le
  have hnull := P.finrank_range_add_finrank_ker
  omega

/-- Two real forms that coincide on `ker P` have negative indices differing by
at most the complex rank of `P`, in both directions. -/
theorem negativeIndex_bounds_of_eq_on_ker (f g : V → ℝ) (P : V →ₗ[ℂ] V)
    (hfg : ∀ x ∈ LinearMap.ker P, f x = g x) :
    negativeIndex f ≤ negativeIndex g + Module.finrank ℂ (LinearMap.range P) ∧
    negativeIndex g ≤ negativeIndex f + Module.finrank ℂ (LinearMap.range P) := by
  suffices one : ∀ (u v : V → ℝ), (∀ x ∈ LinearMap.ker P, u x = v x) →
      negativeIndex u ≤ negativeIndex v + Module.finrank ℂ (LinearMap.range P) from
    ⟨one f g hfg, one g f (fun x hx => (hfg x hx).symm)⟩
  intro u v huv
  obtain ⟨W, hW, hdim⟩ := exists_negativeIndex_subspace u
  have hi : NegativeOn v (W ⊓ LinearMap.ker P) := by
    intro x hx hne
    rw [← huv x hx.2]
    exact hW x hx.1 hne
  have h := finrank_le_negativeIndex hi
  have hd := finrank_le_finrank_inf_ker_add_rank W P
  omega

/-- The two-sided Hermitian inertia perturbation bound, in variational form. -/
theorem inertia_add_rank_bounds (A P : V →ₗ[ℂ] V) :
    inertia (A + P) ≤ inertia A + Module.finrank ℂ (LinearMap.range P) ∧
    inertia A ≤ inertia (A + P) + Module.finrank ℂ (LinearMap.range P) := by
  apply negativeIndex_bounds_of_eq_on_ker _ _ P
  intro x hx
  rw [LinearMap.add_apply, (LinearMap.mem_ker.mp hx), add_zero]

/-- Left multiplication by gamma-five cannot increase the rank of the pin. -/
theorem rank_left_comp_le (G P : V →ₗ[ℂ] V) :
    Module.finrank ℂ (LinearMap.range (G.comp P)) ≤ Module.finrank ℂ (LinearMap.range P) := by
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le G (LinearMap.range P)

/-- Propagate a rank budget on the Dirac perturbation to its gamma-five form. -/
theorem inertia_gamma_pin_bounds (G A P : V →ₗ[ℂ] V) (q : ℕ)
    (hP : Module.finrank ℂ (LinearMap.range P) ≤ q) :
    inertia (G.comp (A + P)) ≤ inertia (G.comp A) + q ∧
    inertia (G.comp A) ≤ inertia (G.comp (A + P)) + q := by
  rw [LinearMap.comp_add]
  obtain ⟨ha, hb⟩ := inertia_add_rank_bounds (G.comp A) (G.comp P)
  have hr := rank_left_comp_le G P
  omega

variable {C : Type*} [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]

omit [FiniteDimensional ℂ V] in
/-- Any fine-to-coarse-to-fine factorization costs at most the coarse dimension.
The left factor may absorb gamma-five, the scalar pin and the adjoint. -/
theorem rank_factored_pin_le (L : C →ₗ[ℂ] V) (Q : V →ₗ[ℂ] C) :
    Module.finrank ℂ (LinearMap.range (L.comp Q)) ≤ Module.finrank ℂ C :=
  (Submodule.finrank_mono (LinearMap.range_comp_le_range Q L)).trans L.finrank_range_le

theorem inertia_factored_pin_bounds (A : V →ₗ[ℂ] V) (L : C →ₗ[ℂ] V) (Q : V →ₗ[ℂ] C) :
    inertia (A + L.comp Q) ≤ inertia A + Module.finrank ℂ C ∧
    inertia A ≤ inertia (A + L.comp Q) + Module.finrank ℂ C := by
  obtain ⟨h₁, h₂⟩ := inertia_add_rank_bounds A (L.comp Q)
  have h := rank_factored_pin_le L Q
  omega

/-- Independent endpoint pins are allowed. A strict bare separation exceeding
`2*q` forces strict separation of the two pinned negative indices. -/
theorem pinned_endpoint_separation (A B E F : V →ₗ[ℂ] V) (q : ℕ)
    (hE : Module.finrank ℂ (LinearMap.range E) ≤ q)
    (hF : Module.finrank ℂ (LinearMap.range F) ≤ q)
    (hgap : inertia A + 2*q < inertia B) : inertia (A + E) < inertia (B + F) := by
  have ha := (inertia_add_rank_bounds A E).1
  have hb := (inertia_add_rank_bounds B F).2
  omega

#print axioms inertia_add_inertia_neg_le
#print axioms finrank_le_finrank_inf_ker_add_rank
#print axioms negativeIndex_bounds_of_eq_on_ker
#print axioms inertia_add_rank_bounds
#print axioms rank_left_comp_le
#print axioms inertia_gamma_pin_bounds
#print axioms rank_factored_pin_le
#print axioms inertia_factored_pin_bounds
#print axioms pinned_endpoint_separation

end D10Review
