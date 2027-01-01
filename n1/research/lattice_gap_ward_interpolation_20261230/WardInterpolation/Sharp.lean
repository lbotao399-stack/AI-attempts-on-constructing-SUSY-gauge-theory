import WardInterpolation.Pivots
import Mathlib.Data.Fintype.Option

/-!
# The rank bound cannot be reduced for arbitrary readings

Even constant scalar data can require the additional probe. This example
does not assert that any given lattice theory attains the bound.
-/

noncomputable section

open Module

namespace WardInterpolation

private def graph (r : ℕ) : (Fin r → ℂ) →ₗ[ℂ] (Option (Fin r) → ℂ) where
  toFun x i := match i with
    | some k => x k
    | none => ∑ k, x k
  map_add' x y := by
    funext i
    cases i
    · exact Finset.sum_add_distrib
    · rfl
  map_smul' c x := by
    funext i
    cases i
    · change (∑ i, c • x i) = c • ∑ i, x i
      rw [Finset.smul_sum]
    · rfl

private def spike {r : ℕ} (i : Option (Fin r)) : ℂ := if i = none then 1 else 0

/-- Every set of at most r probes is fitted exactly, yet there is no
global fit, even in the arbitrarily small error sense. This includes r = 0. -/
theorem sharp (r : ℕ) :
    ∃ U : Submodule ℂ (Option (Fin r) → ℂ), finrank ℂ U = r ∧
      ∃ b, (∀ S : Finset (Option (Fin r)), S.card ≤ r →
        ∃ f ∈ U, ∀ i ∈ S, f i = b i) ∧ ¬ Fits U b (r + 1) := by
  have inj : Function.Injective (graph r) := by
    intro x y h
    exact funext fun i => congrFun h (some i)
  have rank : finrank ℂ (LinearMap.range (graph r)) = r := by
    rw [← (LinearEquiv.ofInjective (graph r) inj).finrank_eq, finrank_pi, Fintype.card_fin]
  refine ⟨_, rank, spike, ?_, ?_⟩
  · intro S hS
    have hlt : S.card < (Finset.univ : Finset (Option (Fin r))).card := by
      simpa using Nat.lt_succ_of_le hS
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_not_mem_of_card_lt_card hlt
    cases i with
    | none =>
      refine ⟨0, Submodule.zero_mem _, fun i hi' => ?_⟩
      have ne : i ≠ none := fun h => hi (h ▸ hi')
      simp [spike, ne]
    | some j =>
      let x : Fin r → ℂ := fun k => if k = j then 1 else 0
      refine ⟨graph r x, ⟨x, rfl⟩, ?_⟩
      rintro (_ | k) hk
      · change (∑ i, x i) = 1
        simp [x]
      · have ne : k ≠ j := fun e => hi (e ▸ hk)
        change x k = 0
        simp [x, ne]
  · intro h
    obtain ⟨x, hx⟩ := (fits_iff (LinearMap.range (graph r)) spike).mp (by rwa [rank])
    have zero : ∀ i, x i = 0 := fun i => congrFun hx (some i)
    have bad : (∑ i, x i) = 1 := congrFun hx none
    simp [zero] at bad

end WardInterpolation
end
