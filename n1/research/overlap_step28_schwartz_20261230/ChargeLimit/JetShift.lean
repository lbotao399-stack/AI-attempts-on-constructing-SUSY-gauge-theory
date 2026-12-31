import ChargeLimit.JetPolarization
import ChargeLimit.JetDissipation

/-! Comparison of the squared spatial and time derivatives in a
positive-time diagonal entry. The formal derivative subspace only
needs one-direction positivity, including at each positive time. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Jets
open Complex
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r c : ℝ}
variable {H P : D →ₗ[ℂ] D} {a : Three} {x y : D} {j k m n : ℕ}
variable {L : Submodule ℂ D}

namespace Motion
variable (b : Motion G S H P a)
include b

lemma shifted_bound (q : Positive G S H P L) (hx : x ∈ L) (ht : 0 < t) (hc : 0 < c) :
    |moment G S P t x| ≤ moment G S (shifted H c) t x := by
  rw [b.coefficient ht]
  exact (q.bound x hx t ht).trans (le_add_of_nonneg_right
    (mul_nonneg hc.le (b.heat_nonneg ht x)))

lemma comparison (q : Positive G S H P L) (hx : x ∈ L) (ht : 0 < t) (hc : 0 < c) :
    moment G S (shifted H c) t (P x) ≤ moment G S (shifted H c) t (shifted H c x) := by
  have h : shifted H c x ∈ L := L.add_mem (q.time x hx) (L.smul_mem (c:ℂ) hx)
  exact b.next ht x c
    ((neg_le_abs _).trans (b.shifted_bound q (L.sub_mem h (q.space x hx)) ht hc))
    ((le_abs_self _).trans (b.shifted_bound q (L.add_mem h (q.space x hx)) ht hc))

lemma shifted_square (q : Positive G S H P L) (hx : x ∈ L) (ht : 0 < t) (hc : 0 < c) :
    heatEntry G S (P x) t ≤ heatEntry G S (shifted H c x) t := by
  apply sub_nonneg.mp
  refine positive_shift (f := fun r => heatEntry G S (shifted H c x) r - heatEntry G S (P x) r)
    (g := fun r => -moment G S H r (shifted H c x) - -moment G S H r (P x))
    (M := -(G (P x) (P x)).re) hc ?_ ?_ ?_ ht
  · exact fun r hr => (b.real_time hr _ _).sub (b.real_time hr _ _)
  · intro r hr
    have h := b.comparison q hx hr hc
    rw [b.coefficient hr,b.coefficient hr] at h
    linarith only [h]
  · intro r hr
    linarith only [b.heat_nonneg hr (shifted H c x),b.heat_le hr (P x)]

lemma continuous_square (ht : 0 < t) (x : D) :
    Continuous (fun c : ℝ => heatEntry G S (shifted H c x) t) := by
  simp only [heatEntry,shifted_apply,← b.shifts.translated_apply ht,Polar.plus]
  fun_prop

theorem square (q : Positive G S H P L) (hx : x ∈ L) (ht : 0 < t) :
    heatEntry G S (P x) t ≤ heatEntry G S (H x) t := by
  have h := (b.continuous_square ht x).continuousWithinAt
    (x := 0) (s := Ioi 0)
  have he := ge_of_tendsto h (eventually_mem_nhdsWithin.mono
    (fun _ h' => b.shifted_square q hx ht h'))
  simpa only [shifted_apply,ofReal_zero,zero_smul,add_zero] using he

end Motion
end ChargeLimit.Heat.Jets
