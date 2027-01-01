import SignedPressure.Horizon

/-! A small exceptional set pays the constant term of the tangent bound for the exponential. Its slope may be arbitrarily small. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory
namespace SignedPressure

open SlopeSelection
variable {I E : Set ℝ} [IsFiniteMeasure (volume.restrict I)]
  {f h : ℝ → ℝ} {M T θ δ U ρ : ℝ}

theorem tangent (t : 0 < θ) (p : 0 < δ) (U : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ y z : ℝ, y ≤ U+z → max y 0 ≤ T + δ*Real.exp (θ*z) := by
  let b := U-Real.log (θ*δ)/θ
  refine ⟨|b|,abs_nonneg _,fun y z h => max_le ?_ (by positivity)⟩
  have r := Real.add_one_le_exp (Real.log (θ*δ) + θ*z)
  rw [Real.exp_add,Real.exp_log (mul_pos t p)] at r
  have a : z ≤ δ*Real.exp (θ*z) - Real.log (θ*δ)/θ := by
    apply (le_sub_iff_add_le).mpr
    apply le_of_mul_le_mul_right _ t
    rw [add_mul,div_mul_cancel₀ _ t.ne']
    linarith
  have w : y ≤ b + δ*Real.exp (θ*z) := by unfold b; linarith
  exact w.trans (add_le_add_right (le_abs_self _) _)

theorem combine (mi : MeasurableSet I) (me : MeasurableSet E) (s : E ⊆ I)
    (a : IntegrableOn f I) (b : IntegrableOn h I)
    (g : (∫ x in I, h x) ≤ M) (z : ∀ x ∈ I, 0 ≤ h x)
    (p : 0 < δ) (k : 0 ≤ T) (d : 0 < ρ)
    (low : volume.real I - ρ ≤ volume.real E)
    (u : ∀ x ∈ E, f x ≤ ρ)
    (cap : ∀ x ∈ I, max (f x) 0 ≤ T + δ * h x) :
    (∫ x in I, max (f x) 0) ≤ ρ*(volume.real I+T) + δ*M := by
  let D := I \ E
  have t : D ⊆ I := diff_subset
  have j := mi.diff me
  have v : IntegrableOn (fun _ => ρ) I := integrable_const _
  have w : IntegrableOn (fun _ => T) I := integrable_const _
  have c : IntegrableOn (fun x => δ*h x) I := b.const_mul _
  have r := setIntegral_mono_on a.pos_part ((v.add c).add (w.indicator j)) mi (by
    intro x hx
    simp only [Pi.add_apply]
    by_cases y : x ∈ E
    · rw [indicator_of_not_mem (show x ∉ I \ E from fun q => q.2 y),add_zero]
      exact (max_le (u x y) d.le).trans (le_add_of_nonneg_right (mul_nonneg p.le (z x hx)))
    rw [indicator_of_mem (show x ∈ I \ E from ⟨hx,y⟩)]
    linarith [cap x hx])
  simp only [Pi.add_apply] at r
  have q : IntegrableOn (fun x => ρ + δ*h x) I := v.add c
  rw [integral_add q (w.indicator j), integral_add v c, setIntegral_indicator j,
    inter_eq_right.mpr t, setIntegral_const, setIntegral_const, integral_const_mul,
    smul_eq_mul, smul_eq_mul] at r
  have fin : volume I ≠ ⊤ := by simpa using measure_ne_top (volume.restrict I) univ
  rw [measureReal_diff s me fin] at r
  linarith [mul_le_mul_of_nonneg_left g p.le,mul_le_mul_of_nonneg_right (sub_le_comm.mp low) k]

end SignedPressure

#print axioms SignedPressure.tangent
#print axioms SignedPressure.combine
