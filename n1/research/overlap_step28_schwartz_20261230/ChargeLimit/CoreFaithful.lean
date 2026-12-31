import ChargeLimit.CoreGraph

/-! Null tests at one positive separation. Repeated
halving recovers an undamped vector without assuming a
spectral decomposition or a strictly positive Gram form. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v : C.H}

namespace ShiftLaw
variable (w : ShiftLaw G S)
include w

lemma half_zero (ht : 0 < t) (h : w.step C t 0 u = 0) :
    w.step C (t/2) 0 u = 0 := by
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    w.adjoint C (half_pos ht),neg_zero,← mul_apply_eq_comp,
    ← w.compose C (half_pos ht) (half_pos ht),zero_add,add_halves,h,inner_zero_right]

lemma at_positive (ht : 0 < t) (h : w.step C t 0 u = 0) : u = 0 := by
  let f (n : ℕ) := t * (1/2:ℝ)^n
  have hp (n : ℕ) : 0 < f n := by unfold f; positivity
  have hf : Tendsto f atTop (𝓝[>] 0) := by
    have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).const_mul t
    rw [mul_zero] at he
    exact tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall hp⟩
  have hz (n : ℕ) : w.step C (f n) 0 u = 0 := by
    induction n with
    | zero => simpa [f] using h
    | succ n ih =>
      rw [show f (n+1) = f n/2 by simp [f,pow_succ]; ring]
      exact w.half_zero (hp n) ih
  exact tendsto_nhds_unique_of_eventuallyEq ((w.recovery C u).comp hf)
    tendsto_const_nhds (Eventually.of_forall hz)

theorem faithful (C : Carrier G) (ht : 0 < t) (a : Three) :
    Function.Injective (w.step C t a) := by
  intro u v h
  apply sub_eq_zero.mp
  apply w.at_positive (add_pos ht ht)
  rw [← neg_add_cancel a, w.compose C ht ht,mul_apply_eq_comp,map_sub,h,sub_self,map_zero]

theorem one_level (C : Carrier G) (ht : 0 < t) (a : Three) (A : Module.End ℂ D) :
    (∀ x, G x (S t a (A x)) = 0) ↔ ∀ x, C.eval (A x) = 0 := by
  constructor
  · intro h x
    let B : Entries D := (w.translated ht a).compl₂ A
    have hd (y : D) : B y y = 0 := (w.translated_apply ht a y (A y)).trans (h y)
    apply w.faithful C ht a
    apply C.words.total.eq_of_inner_right ℂ
    intro y
    rw [map_zero,inner_zero_right,w.action C ht,C.form,← w.translated_apply ht]
    change B y x = 0
    rw [Polar.mixed B y x]
    simp only [hd,sub_self,mul_zero,zero_div]
  intro h x
  rw [← C.form,← w.action C ht,h,map_zero,inner_zero_right]

end ShiftLaw
end ChargeLimit.Heat
