import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.ModularLattice

/-!
# A filtered section on the joint image

At each level extend the previously chosen complement inside the new
space. The union meets the observation kernel trivially. A left inverse
on this union then recovers compatible representatives at every weight.
-/

noncomputable section

namespace WardInterpolation

variable {L Q : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup Q] [Module ℂ Q]

/-- Extend W to a complement of the invisible directions inside D. -/
theorem extend_visible (K D W : Submodule ℂ L) (hw : W ≤ D) (hd : Disjoint W K) :
    ∃ U : Submodule ℂ L, W ≤ U ∧ U ≤ D ∧ Disjoint U K ∧ D ≤ U ⊔ K := by
  obtain ⟨C, hc⟩ := Submodule.exists_isCompl ((K ⊓ D) ⊔ W)
  have h : IsCompl (K ⊓ D) (W ⊔ C) :=
    Disjoint.isCompl_sup_right_of_isCompl_sup_left (hd.symm.mono_left inf_le_left) hc
  refine ⟨(W ⊔ C) ⊓ D, le_inf le_sup_left hw, inf_le_right, ?_, ?_⟩
  · rw [disjoint_iff, inf_assoc, inf_comm D, inf_comm, h.inf_eq_bot]
  · have e : (K ⊓ D) ⊔ (W ⊔ C) ⊓ D = D := by
      rw [← sup_inf_assoc_of_le _ inf_le_right, h.sup_eq_top, top_inf_eq]
    exact e.ge.trans (sup_le (inf_le_left.trans le_sup_right) le_sup_left)

/-- There is one linear representative selector, valid on every level.
No finite-dimensionality, exhaustion or invariance is needed here. -/
theorem filtered_section (D : ℕ → Submodule ℂ L) (mono : Monotone D) (a : L →ₗ[ℂ] Q) :
    ∃ j : Q →ₗ[ℂ] L, ∀ n, ∀ y ∈ (D n).map a, a (j y) = y ∧ j y ∈ D n := by
  classical
  let K := LinearMap.ker a
  let good (n : ℕ) (W : Submodule ℂ L) := W ≤ D n ∧ Disjoint W K ∧ D n ≤ W ⊔ K
  let R (n : ℕ) := {W : Submodule ℂ L // good n W}
  obtain ⟨B, _, hB⟩ := extend_visible K (D 0) ⊥ bot_le disjoint_bot_left
  have step (n : ℕ) (W : R n) : ∃ U : R (n + 1), W.val ≤ U.val := by
    obtain ⟨U, hu, hU⟩ := extend_visible K (D (n + 1)) W.val
      (W.property.1.trans (mono (Nat.le_succ n))) W.property.2.1
    exact ⟨⟨U, hU⟩, hu⟩
  let r : ∀ n, R n := Nat.rec (motive := R) ⟨B, hB⟩ (fun n W => (step n W).choose)
  let W (n : ℕ) := (r n).val
  have hm : Monotone W := monotone_nat_of_le_succ fun n => (step n (r n)).choose_spec
  let U := ⨆ n, W n
  have hd : Disjoint U K := by
    apply Submodule.disjoint_def.mpr
    intro x hx hk
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed W hm.directed_le).mp hx
    exact Submodule.disjoint_def.mp (r n).property.2.1 x hn hk
  let t := a.comp U.subtype
  have ht : LinearMap.ker t = ⊥ := by
    apply bot_unique
    intro x hx
    change x = (0 : U)
    exact Subtype.ext (Submodule.disjoint_def.mp hd x.val x.property hx)
  obtain ⟨j, hj⟩ := t.exists_leftInverse_of_injective ht
  refine ⟨U.subtype.comp j, ?_⟩
  rintro n _ ⟨x, hx, rfl⟩
  obtain ⟨w, hw, k, hk, rfl⟩ := Submodule.mem_sup.mp ((r n).property.2.2 hx)
  have zero : a k = 0 := hk
  have fix : (U.subtype.comp j) (a w) = w :=
    congrArg Subtype.val (LinearMap.congr_fun hj ⟨w, (le_iSup W n) hw⟩)
  rw [map_add, zero, add_zero, fix]
  exact ⟨rfl, (r n).property.1 hw⟩

/-- One linear selector works for every current. Equal corrected readings
give literally equal labels, even for different currents. -/
theorem common_lift {K : Type*} (D : ℕ → Submodule ℂ L) (mono : Monotone D)
    (exhaust : ∀ x, ∃ n, x ∈ D n) (a : L →ₗ[ℂ] Q) (b : K → L →ₗ[ℂ] Q)
    (mem : ∀ α k, ∀ x ∈ D k, b α x ∈ (D (k + 1)).map a) :
    ∃ δ : K → Module.End ℂ L, (∀ α x, a (δ α x) = b α x) ∧
      (∀ α k, ∀ x ∈ D k, δ α x ∈ D (k + 1)) ∧
      ∀ α β x y, b α x = b β y → δ α x = δ β y := by
  obtain ⟨j, hj⟩ := filtered_section D mono a
  refine ⟨fun α => j.comp (b α), ?_, fun α k x hx => (hj _ _ (mem α k x hx)).2,
    fun _ _ _ _ e => congrArg j e⟩
  intro α x
  obtain ⟨k, hx⟩ := exhaust x
  exact (hj _ _ (mem α k x hx)).1

end WardInterpolation
end
