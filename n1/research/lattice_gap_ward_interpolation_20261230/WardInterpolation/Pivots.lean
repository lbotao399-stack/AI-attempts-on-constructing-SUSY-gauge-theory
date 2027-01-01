import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Interpolation on arbitrary sets of probes

Only the *image* of the observation map has to be finite dimensional.
The probes need no topology or countability. They may include different
selections of a lattice trajectory in a single test.
-/

noncomputable section

open Module

namespace WardInterpolation

variable {I Y : Type*} [AddCommGroup Y] [Module ℂ Y]

/-- At most the rank many coordinates separate a finite-dimensional
space of readings. Each nontrivial observation drops the dimension. -/
theorem separating (U : Submodule ℂ (I → Y)) [FiniteDimensional ℂ U] :
    ∃ S : Finset I, S.card ≤ finrank ℂ U ∧
      ∀ f ∈ U, (∀ i ∈ S, f i = 0) → f = 0 := by
  classical
  suffices aux : ∀ n : ℕ, ∀ W : Submodule ℂ (I → Y), W ≤ U → finrank ℂ W ≤ n →
      ∃ S : Finset I, S.card ≤ n ∧ ∀ f ∈ W, (∀ i ∈ S, f i = 0) → f = 0 from
    aux _ U le_rfl le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hW hn
    haveI := Submodule.finiteDimensional_of_le hW
    by_cases z : ∀ f ∈ W, f = 0
    · exact ⟨∅, Nat.zero_le _, fun f hf _ => z f hf⟩
    push_neg at z
    obtain ⟨g, hg, hne⟩ := z
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    let V := W ⊓ LinearMap.ker (LinearMap.proj i : (I → Y) →ₗ[ℂ] Y)
    have lt : V < W := lt_iff_le_not_le.mpr ⟨inf_le_left, fun h => hi (h hg).2⟩
    have vlt := lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt lt) hn
    obtain ⟨S, hS, sep⟩ := ih _ vlt V (lt.le.trans hW) le_rfl
    refine ⟨insert i S, ?_, fun f hf hz => ?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt (lt_of_le_of_lt hS vlt))
    · exact sep f ⟨hf, hz i (Finset.mem_insert_self _ _)⟩
        fun j hj => hz j (Finset.mem_insert_of_mem hj)

/-- Rank plus one probes suffice. The extra probe varies over the whole
index type, while the separating set is kept fixed. -/
theorem mem_of_small_restrictions (U : Submodule ℂ (I → Y)) [FiniteDimensional ℂ U]
  {b : I → Y} (h : ∀ S : Finset I, S.card ≤ finrank ℂ U + 1 →
    ∃ f ∈ U, ∀ i ∈ S, f i = b i) : b ∈ U := by
  classical
  obtain ⟨S, hS, sep⟩ := separating U
  obtain ⟨f, hf, hfit⟩ := h S (hS.trans (Nat.le_succ _))
  have he : f = b := by
    funext i
    obtain ⟨g, hg, hmatch⟩ := h (insert i S)
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hS))
    have e : f = g := by
      apply sub_eq_zero.mp
      apply sep _ (U.sub_mem hf hg)
      intro j hj
      exact sub_eq_zero.mpr ((hfit j hj).trans (hmatch j (Finset.mem_insert_of_mem hj)).symm)
    rw [e, hmatch i (Finset.mem_insert_self _ _)]
  exact he ▸ hf

/-- Approximation is simultaneous only within each finite set. Both the
representative and its size may depend on that set and the tolerance. -/
def Fits (U : Submodule ℂ (I → ℂ)) (b : I → ℂ) (n : ℕ) : Prop :=
  ∀ S : Finset I, S.card ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ f ∈ U, ∀ i ∈ S, ‖b i - f i‖ < ε

/-- The restriction to any one finite set has closed range. This is
closure in a finite product, with no norm on the space of all probes. -/
theorem exact_on (U : Submodule ℂ (I → ℂ)) [FiniteDimensional ℂ U]
    {b : I → ℂ} {n : ℕ} (h : Fits U b n) (S : Finset I) (hS : S.card ≤ n) :
    ∃ f ∈ U, ∀ i ∈ S, f i = b i := by
  let r : U →ₗ[ℂ] (↥S → ℂ) :=
    { toFun := fun f i => f.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hb : (fun i : ↥S => b i.val) ∈ LinearMap.range r := by
    apply (LinearMap.range r).closed_of_finiteDimensional.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f, hf, hfit⟩ := h S hS ε hε
    refine ⟨r ⟨f, hf⟩, ⟨_, rfl⟩, (dist_pi_lt_iff hε).2 fun i => ?_⟩
    rw [dist_eq_norm]
    exact hfit i.val i.property
  obtain ⟨f, hf⟩ := hb
  exact ⟨f.val, f.property, fun i hi => congrFun hf ⟨i, hi⟩⟩

theorem fits_iff (U : Submodule ℂ (I → ℂ)) [FiniteDimensional ℂ U]
    (b : I → ℂ) : Fits U b (finrank ℂ U + 1) ↔ b ∈ U := by
  classical
  constructor
  · exact fun h => mem_of_small_restrictions U (exact_on U h)
  · exact fun hb _ _ _ hε => ⟨b, hb, fun i _ => by simpa using hε⟩

/-- A missing common label has a finite obstruction with a strictly
positive error floor. The same probe list rejects every candidate. -/
theorem obstruction (U : Submodule ℂ (I → ℂ)) [FiniteDimensional ℂ U]
    {b : I → ℂ} (h : b ∉ U) :
    ∃ S : Finset I, S.card ≤ finrank ℂ U + 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ f ∈ U, ∃ i ∈ S, ε ≤ ‖b i - f i‖ := by
  have h' : ¬ Fits U b (finrank ℂ U + 1) := fun hfit => h ((fits_iff U b).mp hfit)
  unfold Fits at h'
  push_neg at h'
  exact h'

end WardInterpolation
end
