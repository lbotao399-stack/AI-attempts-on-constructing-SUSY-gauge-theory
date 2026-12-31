import ChargeLimit.JetPositive

/-! A positive scalar shift of the time generator leaves both
one-direction inequalities positive. Polarizing against the opposite
linear combinations compares the next pair of derivatives. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Jets
open Complex
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r c : ℝ}
variable {H P : D →ₗ[ℂ] D} {a : Three} {x y : D} {j k m n : ℕ}
variable {L : Submodule ℂ D}

def shifted (H : D →ₗ[ℂ] D) (c : ℝ) := H + (c:ℂ) • LinearMap.id

lemma shifted_apply (H : D →ₗ[ℂ] D) (c : ℝ) (x : D) :
    shifted H c x = H x + (c:ℂ) • x := rfl

lemma sum_form (B : Entries D) (T : D →ₗ[ℂ] D) (x y : D) :
    (B (x-y) (T (x-y))).re + (B (x+y) (T (x+y))).re =
      2*((B x (T x)).re + (B y (T y)).re) := by
  simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,sub_re,add_re]
  ring

lemma diff_form (B : Entries D) (T : D →ₗ[ℂ] D) (x y : D) :
    (B (x-y) (T (x-y))).re - (B (x+y) (T (x+y))).re =
      -2*((B x (T y)).re + (B y (T x)).re) := by
  simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,sub_re,add_re]
  ring

namespace Motion
variable (b : Motion G S H P a)
include b

lemma coefficient (ht : 0 < t) (x : D) (c : ℝ) :
    moment G S (shifted H c) t x = moment G S H t x + c*heatEntry G S x t := by
  simp only [moment,heatEntry,shifted_apply,← b.shifts.translated_apply ht,map_add,
    map_smul,smul_eq_mul,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

lemma cross_equality (ht : 0 < t) (x : D) (c : ℝ) :
    (G (shifted H c x) (S t 0 (P (P x)))).re =
      moment G S (shifted H c) t (P x) := by
  rw [b.sym_space ht,shifted_apply,map_add,map_smul,b.commute]
  have he := b.shifts.swapped b.gram ht 0 (P x) (shifted H c (P x))
  rw [neg_zero,star_def] at he
  exact (congrArg re he).trans (conj_re _)

lemma next (ht : 0 < t) (x : D) (c : ℝ)
    (hu : -moment G S P t (shifted H c x - P x) ≤
      moment G S (shifted H c) t (shifted H c x - P x))
    (hv : moment G S P t (shifted H c x + P x) ≤
      moment G S (shifted H c) t (shifted H c x + P x)) :
    moment G S (shifted H c) t (P x) ≤ moment G S (shifted H c) t (shifted H c x) := by
  have h₁ := sum_form (b.shifts.translated ht 0) (shifted H c) (shifted H c x) (P x)
  have h₂ := diff_form (b.shifts.translated ht 0) P (shifted H c x) (P x)
  have he : P (shifted H c x) = shifted H c (P x) := by
    rw [shifted_apply,shifted_apply,map_add,map_smul,b.commute]
  simp only [b.shifts.translated_apply] at h₁ h₂
  rw [b.cross_equality ht,he] at h₂
  unfold moment at hu hv h₂ ⊢
  linarith only [h₁,h₂,hu,hv]

end Motion
end ChargeLimit.Heat.Jets
