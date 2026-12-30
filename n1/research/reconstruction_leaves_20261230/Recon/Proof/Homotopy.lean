import Recon.Stmt.Free
import Recon.Proof.FreeTools

/-!
# The node `Homotopy`

`Dh = Q̄⁰_- hom + hom Q̄⁰_-` is the derivation `l ↦ l - red l`. The algebra is the sum of its eigenspaces for
`k = 0, 1, 2, …`, and `red` is the projection to `k = 0`.
A subspace that `Dh` preserves contains the parts `x_k` of its elements, so one can divide `x_k` by `k`.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- The anticommutator of `Q̄⁰_-` and the homotopy. -/
def Dh : Module.End ℂ Alg := Qb 0 ∘ₗ hom + hom ∘ₗ Qb 0
theorem Dh_apply (x) : Dh x = Qb 0 (hom x) + hom (Qb 0 x) := rfl

theorem isDer_Dh : IsDer 1 Dh :=
  (isDer_Qb 0).anti isDer_hom (fun x => by rw [← par_eq]; exact par_Qb 0 x) (fun x => by rw [← par_eq]; exact par_hom x)
theorem Dh_mul (x y) : Dh (x * y) = x * Dh y + Dh x * y := by simpa using isDer_Dh x y

theorem Qb_Qb (x) : Qb 0 (Qb 0 x) = 0 := by
  have h := (isDer_Qb 0).anti (isDer_Qb 0) (fun x => by rw [← par_eq]; exact par_Qb 0 x) (fun x => by rw [← par_eq]; exact par_Qb 0 x)
  have := der_ext h isDer_zero (by simp) (by simp) (by simp) (by simp) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [← two_smul ℂ] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- The part with `k` letters outside the cohomology. -/
def Gk (k : ℕ) : Submodule ℂ Alg where
  carrier := {x | Dh x = (k : ℂ) • x ∧ red x = if k = 0 then x else 0}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => ⟨by rw [map_add, hx.1, hy.1, smul_add], by rw [map_add, hx.2, hy.2]; split_ifs <;> simp⟩
  smul_mem' := fun c x hx => ⟨by rw [map_smul, hx.1, smul_comm], by rw [map_smul, hx.2]; split_ifs <;> simp⟩

theorem Gk_mul {j k : ℕ} {x y : Alg} (hx : x ∈ Gk j) (hy : y ∈ Gk k) : x * y ∈ Gk (j + k) := by
  refine ⟨?_, ?_⟩
  · rw [Dh_mul, hx.1, hy.1, mul_smul_comm, smul_mul_assoc, ← add_smul, Nat.cast_add, add_comm]
  · rw [map_mul, hx.2, hy.2]
    by_cases a : j = 0 <;> by_cases b : k = 0 <;> simp [a, b]

theorem Gk_top (x : Alg) : x ∈ ⨆ k, Gk k := by
  have two (a b : Alg) (ha : a ∈ Gk 0) (hb : b ∈ Gk 1) : a + b ∈ ⨆ k, Gk k :=
    add_mem (Submodule.mem_iSup_of_mem 0 ha) (Submodule.mem_iSup_of_mem 1 hb)
  have r (p : Spin) : μb 0 * div p + r0 p = p := by rw [mul_div, sub_add_cancel]
  refine alg_ind (C := fun x => x ∈ ⨆ k, Gk k) (fun c => ?_) (fun c p => ?_) (fun c p => ?_) (fun c p => ?_) (fun c p => ?_) (fun x y hx hy => ?_)
    (fun x y => add_mem) x
  · exact Submodule.mem_iSup_of_mem 0 ⟨by rw [isDer_Dh.c]; simp, by simp⟩
  · have := two (lam c (r0 p)) (lam c (μb 0 * div p)) ⟨by simp [Dh_apply], by simp [r0_r0]⟩
      ⟨by simp [Dh_apply], by simp⟩
    rwa [← lam_add, add_comm, r] at this
  · exact Submodule.mem_iSup_of_mem 1 ⟨by simp [Dh_apply], by simp⟩
  · exact Submodule.mem_iSup_of_mem 1 ⟨by simp [Dh_apply], by simp⟩
  · have := two (Fbar c (r0 p)) (Fbar c (μb 0 * div p)) ⟨by simp [Dh_apply], by simp [r0_r0]⟩
      ⟨by simp [Dh_apply], by simp⟩
    rwa [← Fbar_add, add_comm, r] at this
  · beta_reduce at *
    refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ k, Gk k) hx (fun j x hx => ?_) (by simp)
      (fun a b ha hb => by beta_reduce at *; rw [add_mul]; exact add_mem ha hb)
    refine Submodule.iSup_induction _ (motive := fun y => x * y ∈ ⨆ k, Gk k) hy (fun k y hy => ?_) (by simp)
      (fun a b ha hb => by beta_reduce at *; rw [mul_add]; exact add_mem ha hb)
    exact Submodule.mem_iSup_of_mem _ (Gk_mul hx hy)

/-- A subspace that an operator preserves contains the parts of its elements for different eigenvalues. -/
theorem parts_mem {V : Type*} [AddCommGroup V] [Module ℂ V] (D : Module.End ℂ V) (K : Submodule ℂ V) (hK : ∀ x ∈ K, D x ∈ K) (s : Finset ℕ) :
    ∀ f : ℕ → V, (∀ k, D (f k) = (k : ℂ) • f k) → ∑ k ∈ s, f k ∈ K → ∀ k ∈ s, f k ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro f hf h
    have h' : ∑ k ∈ s, ((k : ℂ) - a) • f k ∈ K := by
      have := K.sub_mem (hK _ h) (K.smul_mem (a : ℂ) h)
      rwa [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha, hf, sub_self, zero_add,
        Finset.sum_congr rfl fun k _ => by rw [hf, ← sub_smul]] at this
    have hs : ∀ k ∈ s, f k ∈ K := fun k hk => by
      have := ih (fun k => ((k : ℂ) - a) • f k) (fun k => by rw [map_smul, hf, smul_comm]) h' k hk
      refine (K.smul_mem_iff (sub_ne_zero.2 ?_)).1 this
      exact fun e => ha (Nat.cast_injective (R := ℂ) e ▸ hk)
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · rw [Finset.sum_insert ha] at h
      exact (K.add_mem_iff_left (K.sum_mem hs)).1 h
    · exact hs k hk

/-- **The node `Homotopy`.** -/
theorem homotopy : Homotopy := fun S S' h x hx c => by
  classical
  obtain ⟨f, hf, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (Gk_top x)
  have e : ∑ k ∈ f.support, f k = x := e
  have hK : ∀ x ∈ S ⊓ LinearMap.ker (Qb 0), Dh x ∈ S ⊓ LinearMap.ker (Qb 0) := fun x hx =>
    ⟨(h x hx.1).2, show Qb 0 (Dh x) = 0 by rw [Dh_apply, LinearMap.mem_ker.1 hx.2, map_zero, add_zero, Qb_Qb]⟩
  have p := parts_mem Dh _ hK f.support f (fun k => (hf k).1) (by rw [e]; exact ⟨hx, c⟩)
  have hy : ∑ k ∈ f.support, ((k : ℂ)⁻¹) • f k ∈ S ⊓ LinearMap.ker (Qb 0) := Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (p k hk)
  refine ⟨hom (∑ k ∈ f.support, ((k : ℂ)⁻¹) • f k), (h _ hy.1).1, ?_⟩
  have q := Dh_apply (∑ k ∈ f.support, ((k : ℂ)⁻¹) • f k)
  rw [LinearMap.mem_ker.1 hy.2, map_zero, add_zero] at q
  rw [← q, ← e, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, (hf k).1, (hf k).2]
  by_cases k0 : k = 0
  · simp [k0]
  · rw [if_neg k0, zero_add, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 k0), one_smul]

example : Homotopy := homotopy

end Recon.Free

#print axioms Recon.Free.homotopy
