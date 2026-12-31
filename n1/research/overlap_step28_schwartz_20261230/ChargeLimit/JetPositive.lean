import ChargeLimit.JetMotion

/-! The one-axis form on a space stable under the formal jets.
There is no invariance requirement under finite spatial shifts. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Jets
open Complex
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r c : ℝ}
variable {H P : D →ₗ[ℂ] D} {a : Three} {x y : D} {j k m n : ℕ}
variable {L : Submodule ℂ D}

open Spectral

def moment (G : Entries D) (S : ℝ → Three → D → D) (H : D →ₗ[ℂ] D)
    (t : ℝ) (x : D) := (G x (S t 0 (H x))).re

def Dominates (G : Entries D) (S : ℝ → Three → D → D)
    (H P : D →ₗ[ℂ] D) (x : D) : Prop :=
  ∀ t, 0 < t → |moment G S P t x| ≤ moment G S H t x

structure Stable (H P : D →ₗ[ℂ] D) (L : Submodule ℂ D) : Prop where
  time : ∀ x ∈ L, H x ∈ L
  space : ∀ x ∈ L, P x ∈ L

structure Positive (G : Entries D) (S : ℝ → Three → D → D)
    (H P : D →ₗ[ℂ] D) (L : Submodule ℂ D) : Prop extends Stable H P L where
  bound : ∀ x ∈ L, Dominates G S H P x

namespace Motion
variable (b : Motion G S H P a)
include b

lemma from_pauli {p : Fin 4 → ℝ} (ht : 0 < t) (h : Axes G S t x p)
    (hp : ∀ u, Rep.Half (spin u) p) :
    |moment G S P t x| ≤ moment G S H t x := by
  have h₁ := neg_injective ((b.real_time ht x x).unique h.time)
  have h₂ := mul_left_cancel₀ I_ne_zero ((b.space_zero ht x x).unique
    (h.direction b.shifts b.gram ht a))
  unfold moment
  rw [h₁,h₂,ofReal_re]
  simpa only [b.unit,one_mul] using pair_bound ((Spectral.cone_iff p).mpr hp) a

lemma from_flux {p : Fin 4 → ℝ} {A : ℕ → Flux.Local D} (ht : 0 < t)
    (h : Axes G S t x p) (u : Flux.Reading G S t x p c A) :
    |moment G S P t x| ≤ moment G S H t x :=
  b.from_pauli ht h (u.squares.half b.gram b.shifts ht)

lemma heat_nonneg (ht : 0 < t) (x : D) : 0 ≤ heatEntry G S x t := by
  have h := b.gram.positive (S (t/2) 0 x)
  rwa [b.shifts.collapse (half_pos ht),add_halves] at h

lemma heat_le (ht : 0 < t) (x : D) : heatEntry G S x t ≤ (G x x).re := by
  let C := b.gram.carrier
  have h := pow_le_pow_left₀ (norm_nonneg _) (b.shifts.contract C (half_pos ht) 0 x) 2
  rwa [← C.square,← C.square,b.shifts.collapse (half_pos ht),add_halves] at h

end Motion
end ChargeLimit.Heat.Jets
