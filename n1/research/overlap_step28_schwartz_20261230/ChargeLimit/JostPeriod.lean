import ChargeLimit.JostEdge
import ChargeLimit.BoostApproximation
import Mathlib.Algebra.Field.Periodic

/-! Reflection in the boost plane gives the reverse relation for
the very same two holomorphic evaluations. Thus the modulus, without
any choice of square root of a phase, has imaginary period 2πi. -/
noncomputable section
open Paper Complex
open scoped Real InnerProductSpace
namespace ChargeLimit.Wedge
open Physical Ordered
variable {T : QuantumTheory} (W : SectorBase T) {k : ℕ} {a : ℝ} (x : Vacua.Fixed W)
  {y : Points k}

theorem modulus_period (hs : SpectrumCondition T) (ha : a ≠ 0) (hy : y ∈ region k true)
    (l : Fin k → Paper.Field) (u : ℂ) :
    ‖value W a x l (turn true y) (u + 4 * quarter true)‖ =
      ‖value W a x l (turn true y) u‖ := by
  have h := edge_swap W x hs ha hy l (u + quarter true)
  have g := edge_swap W x hs ha (mirror_region hy) l (u + 3*quarter true)
  rw [add_sub_cancel_right] at h
  rw [mirror_turn,mirror_rev,mirror_turn,quarter_flip] at g
  rw [show u + 3*quarter true - -quarter true = u + 4*quarter true by ring,
    show u + 3*quarter true + -quarter true = u + quarter true + quarter true by ring] at g
  exact g.trans h.symm

theorem strip_liouville {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : ∀ u, ‖f (u + 4 * quarter true)‖ = ‖f u‖)
    (hb : ∃ C, ∀ v : ℂ, |v.im| ≤ 2*π → ‖f v‖ ≤ C) (u w : ℂ) :
    f u = f w := by
  apply hf.apply_eq_apply_of_bounded _ u w
  obtain ⟨C,hC⟩ := hb
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨C,?_⟩
  rintro _ ⟨v,rfl⟩
  have h : Function.Periodic (fun r : ℝ => ‖f (v.re + (r:ℂ)*I)‖) (2*π) := by
    intro r
    dsimp only
    rw [show (v.re:ℂ) + ((r+2*π:ℝ):ℂ)*I =
        v.re + (r:ℂ)*I + 4 * quarter true by simp [quarter,way]; ring,hp]
  obtain ⟨s,hs,he⟩ := h.exists_mem_Ico₀ (by positivity) v.im
  rw [re_add_im] at he
  rw [he]
  exact hC _ (by simpa [abs_of_nonneg hs.1] using hs.2.le)

theorem turn_constant (hs : SpectrumCondition T) (ha : a ≠ 0) (hy : y ∈ region k true)
    (l : Fin k → Paper.Field) (u w : ℂ) :
    value W a x l (turn true y) u = value W a x l (turn true y) w := by
  apply strip_liouville (value_entire W x l (turn_inside hy)) (modulus_period W x hs ha hy l)
  obtain ⟨v,hv⟩ := amplitude_vector W l (turn_inside hy)
  obtain ⟨C,hC⟩ := strip_bound W ha x (2*π)
  refine ⟨C * ‖v‖,fun z hz => ?_⟩
  rw [value,hv]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _))

end ChargeLimit.Wedge
