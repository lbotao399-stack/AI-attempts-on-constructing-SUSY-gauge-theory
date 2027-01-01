import ReadingFit.Order

/-! The estimate used to invert the diagonal block. The norm argument is independent of any charge action. It can be applied with the weight dependent scale and the numerical error in Columns (5). -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {M H : Module.End ℂ Y} {a : ℂ} {C ε : ℝ}

theorem lower_bound (c : 0 ≤ C) (h : ∀ v, ‖v‖ ≤ C * ‖H v‖)
    (e : ∀ v, ‖a • M v - H v‖ ≤ ε * ‖v‖) (v : Y) :
    (1-C*ε) * ‖v‖ ≤ C * ‖a‖ * ‖M v‖ := by
  have t : ‖H v‖ ≤ ‖a • M v‖ + ‖a • M v - H v‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (a • M v) (a • M v - H v)
  rw [norm_smul] at t
  have p := (h v).trans (mul_le_mul_of_nonneg_left (t.trans (add_le_add_left (e v) _)) c)
  linarith

theorem bounded_inverse (c : 0 ≤ C) (h : ∀ v, ‖v‖ ≤ C * ‖H v‖)
    (e : ∀ v, ‖a • M v - H v‖ ≤ ε * ‖v‖) (t : C*ε ≤ 1/2) (v : Y) :
    ‖v‖ ≤ 2 * C * ‖a‖ * ‖M v‖ := by
  nlinarith [lower_bound c h e v, norm_nonneg v]

theorem isomorphism [FiniteDimensional ℂ Y] (c : 0 ≤ C) (h : ∀ v, ‖v‖ ≤ C * ‖H v‖)
    (e : ∀ v, ‖a • M v - H v‖ ≤ ε * ‖v‖) (t : C*ε ≤ 1/2) : Bijective M := by
  suffices k : Injective M from ⟨k,LinearMap.injective_iff_surjective.mp k⟩
  intro x y he
  have r := bounded_inverse c h e t (x-y)
  rw [map_sub,he,sub_self,norm_zero,mul_zero] at r
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm r (norm_nonneg _)))

end ReadingFit

#print axioms ReadingFit.lower_bound
#print axioms ReadingFit.bounded_inverse
#print axioms ReadingFit.isomorphism
