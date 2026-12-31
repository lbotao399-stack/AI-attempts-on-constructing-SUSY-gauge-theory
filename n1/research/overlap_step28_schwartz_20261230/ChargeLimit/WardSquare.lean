import ChargeLimit.WardScalar

/-! One quadratic number per compact test and output component.
On a Wightman sector this is exactly a squared norm. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent)
open Physical.Frames (coefficient block kernel expand)
variable {z y : ℂ} {α : Fin 4}
variable {f : Test} (hf : HasCompactSupport (⇑f))

def square (D : Data) (z y : ℂ) (α : Fin 4) {f : Test} (hf : HasCompactSupport (⇑f)) :=
  ∑ μ, ∑ b, star (Physical.Frames.coefficient z y μ α b) *
    pairing D z y α b (Physical.partial_compact hf μ) hf

theorem square_eq (W : IsWightman T) (z y : ℂ) (α : Fin 4) :
    square (sector T) z y α hf =
      ⟪(divCurrent T z y α f (vacuum (kin W)):T.H),
        (divCurrent T z y α f (vacuum (kin W)):T.H)⟫_ℂ := by
  simp only [square,pairing_eq _ _ W]
  have he (v : T.H) :
      ⟪(divCurrent T z y α f (vacuum (kin W)):T.H),v⟫_ℂ =
        ∑ μ, ∑ b, star (Physical.Frames.coefficient z y μ α b) *
          ⟪(T.field b (partialTest f μ) (vacuum (kin W)):T.H),v⟫_ℂ := by
    simp only [divCurrent,expand,LinearMap.sum_apply,LinearMap.smul_apply,
      Submodule.coe_sum,Submodule.coe_smul,sum_inner,inner_smul_left]
    rfl
  exact (he _).symm

theorem square_norm (W : IsWightman T) (z y : ℂ) (α : Fin 4) :
    (square (sector T) z y α hf).re = ‖(divCurrent T z y α f (vacuum (kin W)):T.H)‖^2 := by
  rw [square_eq hf W]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem detect (W : IsWightman T) (z y : ℂ) (α : Fin 4) :
    square (sector T) z y α hf = 0 ↔ divCurrent T z y α f = 0 := by
  rw [square_eq hf W]
  constructor
  · intro h
    exact (Physical.Moment.div z y α hf).separating W
      (Subtype.ext (inner_self_eq_zero.mp h))
  intro h
  rw [h,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]

end ChargeLimit.LatticeWard
