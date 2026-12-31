import OrderedIndex.Lifts
import OrderedIndex.Projectors

/-! Adapt the filtration argument of LatticeDag.OneMap.exists_covariant to the quarter action. The range statement is local to the prescribed dimension interval. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.Symmetry LatticeCharacter
open LatticeDag.OneMap
namespace OrderedIndex

variable {tr : Trajectory}

def ContainsThrough (R : ℕ → Renormalization tr) (n₀ n : ℕ) (W : Submodule ℂ Fam) : Prop :=
  ∀ j, n₀ ≤ j → j ≤ n → ∀ V ∈ Label.dim j, fam (R j) V ∈ W

theorem glue_maps (n₀ : ℕ) (R : ℕ → Renormalization tr) (Z : Submodule ℂ Fam) (Zrefl : ∀ μ, ∀ F ∈ Z, frefl μ F ∈ Z)
    (stable : ∀ F ∈ Z, familyQuarter F ∈ Z)
    (refl : ∀ n, n₀ ≤ n → ∀ μ, ∀ V ∈ Label.dim n, fam (R n) (lrefl μ V) - frefl μ (fam (R n) V) ∈ Z)
    (quarter : ∀ n, n₀ ≤ n → commutesMod (R n) n Z)
    (older : ∀ n, n₀ ≤ n → ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim n, fam (R (n + 1)) V - fam (R n) W ∈ Z) :
    ∃ R' : Renormalization tr, Covariant R' ∧ Aligned R' ∧ (∀ V ∈ Label.dim n₀, fam R' V - fam (R n₀) V ∈ Z) ∧
      (∀ n, n₀ ≤ n → ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim n, fam (R n) V - fam R' W ∈ Z) ∧
      ∀ n, n₀ ≤ n → ∀ W : Submodule ℂ Fam, Z ≤ W → ContainsThrough R n₀ n W →
        ∀ V ∈ Label.dim n, fam R' V ∈ W := by
  choose S hS Sr Sp using fun k =>
    lift_one (n₀ + k) (R (n₀ + k)) Z Zrefl stable (refl _ (by omega)) (quarter _ (by omega))
  choose p hp pr pp using fun k => split_filtration (n₀ + k)
  -- the projections respect all dimensions
  have pdim : ∀ k n, ∀ V ∈ Label.dim n, p k V ∈ Label.dim n := fun k n V hV => by
    rcases le_total (n₀ + k) n with h | h
    · exact dim_mono h ((hp k).1 V)
    · rwa [(hp k).2 V (dim_mono h hV)]
  have Qren : ∀ k, IsRen tr (glued S p k) := fun k => by
    induction k with
    | zero => exact (hS 0).1
    | succ k ih => exact fun n V hV => (ih n _ (pdim k n V hV)).add ((hS (k + 1)).1 n _ (sub_mem hV (pdim k n V hV)))
  have Qr : ∀ k μ V, glued S p k (lrefl μ V) = frefl μ (glued S p k V) := fun k μ => by
    induction k with
    | zero => exact Sr 0 μ
    | succ k ih => intro V; rw [glued_succ, glued_succ, pr, ih, ← map_sub, Sr, map_add]
  have Qp : ∀ k V, glued S p k (lQuarter V) = familyQuarter (glued S p k V) := fun k => by
    induction k with
    | zero => exact Sp 0
    | succ k ih => intro V; rw [glued_succ, glued_succ, pp, ih, ← map_sub, Sp, map_add]
  have Qstep : ∀ k, ∀ V ∈ Label.dim (n₀ + k), glued S p (k + 1) V = glued S p k V := fun k V hV => by
    rw [glued_succ, (hp k).2 V hV, sub_self, map_zero, add_zero]
  obtain ⟨M, hM⟩ := exists_glue n₀ _ Qstep
  have hdim : ∀ V, ∃ k, V ∈ Label.dim (n₀ + k) := fun V => (exists_dim V).imp fun k h => dim_mono (by omega) h
  have Mren : IsRen tr M := fun n V hV => by rw [hM n V (dim_mono (by omega) hV)]; exact Qren n n V hV
  obtain ⟨R', rfl⟩ := Mren.exists_ren
  have rot : Aligned R' := by
    apply (aligned_iff _).mpr
    intro V
    obtain ⟨k,hk⟩ := hdim V
    rw [hM k _ (lQuarter_dim _ _ hk),hM k V hk,Qp]
  refine ⟨R', ⟨fun μ V => ?_,aligned_parity rot⟩, rot, fun V hV => ?_, fun n hn => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hdim V
    rw [hM k _ (lrefl_dim μ hk), hM k V hk, Qr]
  · rw [hM 0 V hV]; exact (hS 0).2 V hV
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero =>
      intro V hV
      refine ⟨V, hV, ?_⟩
      rw [hM 0 V hV, ← neg_sub]; exact Z.neg_mem ((hS 0).2 V hV)
    | succ k ih =>
      intro V hV
      -- the old part of `V`
      obtain ⟨W₀, hW₀, h₀⟩ := older (n₀ + k) (by omega) (p k V) ((hp k).1 V)
      obtain ⟨W₁, hW₁, h₁⟩ := ih W₀ hW₀
      -- the new part
      have hc : V - p k V ∈ Label.dim (n₀ + (k + 1)) := sub_mem hV (pdim k _ V hV)
      have h₂ := (hS (k + 1)).2 _ hc
      have e : fam R' (V - p k V) = S (k + 1) (V - p k V) := by
        rw [hM (k + 1) _ hc, glued_succ, map_sub (p k), (hp k).2 _ ((hp k).1 V), sub_self, map_zero, zero_add, sub_zero]
      refine ⟨W₁ + (V - p k V), add_mem (dim_mono (by omega) hW₁) hc, ?_⟩
      have h := sub_mem (add_mem h₀ h₁) h₂
      convert h using 1
      rw [map_add (fam R'), e, map_sub (fam (R (n₀ + (k + 1)))), show n₀ + k + 1 = n₀ + (k + 1) from rfl]
      abel
  · intro n hn W hZ step V hV
    have layer : ∀ k, n₀ + k ≤ n → ∀ U ∈ Label.dim (n₀ + k), S k U ∈ W := by
      intro k hk U hu
      rw [← sub_add_cancel (S k U) (fam (R (n₀ + k)) U)]
      exact W.add_mem (hZ ((hS k).2 _ hu)) (step _ (by omega) hk U hu)
    have stage : ∀ k, n₀ + k ≤ n → ∀ U ∈ Label.dim (n₀ + k), glued S p k U ∈ W := by
      intro k
      induction k with
      | zero => exact layer 0
      | succ k ih =>
        intro hk U hu
        rw [glued_succ]
        exact W.add_mem (ih (by omega) _ ((hp k).1 U))
          (layer _ hk _ (sub_mem hu (pdim k _ U hu)))
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hn
    have hv := show V ∈ Label.dim (n₀ + k) by rwa [← e]
    rw [hM k V hv]
    exact stage k e.ge V hv

end OrderedIndex

#print axioms OrderedIndex.glue_maps
