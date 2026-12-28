import Mathlib.Algebra.Module.BigOperators
import LocalBounds.SignSum

/-!
# Pure powers span every symmetric tensor evaluation

This is a finite identity in an arbitrary complex vector space.
No measure, completion, or finite-dimensional target is needed.
-/
noncomputable section
open Finset Function
namespace XuGap
open Compose
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

variable {m : ℕ} {V Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

def Compose.signedVector (w : Fin m → V) (u : Fin m → Bool) : V :=
  ∑ i, slotSign (u i) • w i

theorem Compose.signed_sum (A : MultilinearMap ℂ (fun _ : Fin m => V) Y)
    (w : Fin m → V) :
    (∑ u, signProduct u • A (fun _ => signedVector w u)) =
    ∑ f : Fin m → Fin m, (∑ u, signCharacter f u) • A (w ∘ f) := by
  have h (u : Fin m → Bool) :
      A (fun _ => signedVector w u) =
      ∑ f : Fin m → Fin m, signProduct (u ∘ f) • A (w ∘ f) := by
    refine (A.map_sum (α:=fun _ => Fin m) (fun _ i => slotSign (u i) • w i)).trans ?_
    exact sum_congr rfl fun f _ =>
      A.map_smul_univ (fun i => slotSign (u (f i))) (w ∘ f)
  simp only [h,Finset.smul_sum,smul_smul,Finset.sum_smul,signCharacter]
  rw [sum_comm]

theorem Compose.symmetric_powers (A : MultilinearMap ℂ (fun _ : Fin m => V) Y)
    (symm : ∀ (w : Fin m → V) (e : Equiv.Perm (Fin m)), A (w ∘ e) = A w) (w : Fin m → V) :
    ∃ c : (Fin m → Bool) → ℂ, A w = ∑ u, c u • A (fun _ => signedVector w u) := by
  classical
  let S := (univ : Finset (Fin m → Fin m)).filter Surjective
  have hs : S.Nonempty := ⟨id,mem_filter.mpr ⟨mem_univ _,surjective_id⟩⟩
  let C : ℂ := (S.card:ℂ) * (Fintype.card (Fin m → Bool) : ℂ)
  have hc : C ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne')
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have eq : (∑ u, signProduct u • A (fun _ => signedVector w u)) = C • A w := by
    rw [signed_sum]
    calc
      _ = ∑ f ∈ S, (∑ u, signCharacter f u) • A (w ∘ f) := by
        refine (sum_subset (filter_subset _ _) ?_).symm
        intro f hf h
        have hn : ¬ Surjective f := fun a => h (mem_filter.mpr ⟨hf,a⟩)
        rw [sign_cancel f hn,zero_smul]
      _ = ∑ _f ∈ S, (Fintype.card (Fin m → Bool) : ℂ) • A w := by
        refine sum_congr rfl fun f hf => ?_
        have hg : Surjective f := (mem_filter.mp hf).2
        let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hg,rfl⟩)
        have a : A (w ∘ f) = A w := symm w e
        simp only [a,sign_perm f hg,sum_const,card_univ,nsmul_eq_mul,mul_one]
      _ = C • A w := by rw [sum_const,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  refine ⟨fun u => C⁻¹ * signProduct u,?_⟩
  simp only [mul_smul,← Finset.smul_sum]
  rw [eq,inv_smul_smul₀ hc]

#print axioms XuGap.Compose.signed_sum
#print axioms XuGap.Compose.symmetric_powers
end XuGap
