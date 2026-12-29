import XuGap.Sprint25LinkHaar
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-!
A one-sided transfer on the actual link space, with the same deletion weight
in both terms. The square of the height is used to allow a quartet at zero.
All functions to be differentiated can be extended smoothly off the chart.
The untransported mass is retained even when a slope vanishes identically.
-/
namespace XuGap.Sprint25

open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n : ℕ} {e : Link n} {g : ℝ → SU2}

structure LinkJet (e : Link n) (g : ℝ → SU2) where
  f : Config n → ℝ
  d : Config n → ℝ
  cf : Continuous f
  cd : Continuous d
  along : ∀ U t, HasDerivAt (fun s => f (shiftLink e (g s) U)) (d (shiftLink e (g t) U)) t

/-- A regularized inverse slope. The input S will be the derivative of the
squared height. Its own derivative includes the curvature contribution. -/
def invFlux (W S : LinkJet e g) (r : ℝ) (hr : 0 < r) : LinkJet e g where
  f U := W.f U * S.f U / (S.f U * S.f U + r)
  d U := ((W.d U * S.f U + W.f U * S.d U) * (S.f U * S.f U + r) -
     W.f U * S.f U * (S.d U * S.f U + S.f U * S.d U + 0)) / (S.f U * S.f U + r)^2
  cf := (W.cf.mul S.cf).div ((S.cf.mul S.cf).add continuous_const)
    (fun U => (add_pos_of_nonneg_of_pos (mul_self_nonneg _) hr).ne')
  cd := by
    have h := W.cf
    have i := W.cd
    have j := S.cf
    have k := S.cd
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro U
      exact pow_ne_zero _ (add_pos_of_nonneg_of_pos (mul_self_nonneg _) hr).ne'
  along U t := by
    have h := S.along U t
    exact ((W.along U t).mul h).div ((h.mul h).add (hasDerivAt_const t r))
      (add_pos_of_nonneg_of_pos (mul_self_nonneg _) hr).ne'

theorem invFlux_remainder (W S : LinkJet e g) (r : ℝ) (hr : 0 < r) (U : Config n) :
    W.f U - (invFlux W S r hr).f U * S.f U = W.f U * r / (S.f U * S.f U + r) := by
  have h : S.f U * S.f U + r ≠ 0 := (add_pos_of_nonneg_of_pos (mul_self_nonneg _) hr).ne'
  simp only [invFlux]
  field_simp
  ring

theorem integral_flux (hg : g 0 = 1) (V A : LinkJet e g)
    (p b : ℝ → ℝ) (hp : ∀ x, HasDerivAt p (b x) x) (hb : Continuous b) :
    (∫ U, b (V.f U) * V.d U * A.f U + p (V.f U) * A.d U ∂linkMeasure n) = 0 := by
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  apply integral_link_deriv e g hg (fun U => p (V.f U) * A.f U) _
    ((cp.comp V.cf).mul A.cf)
    ((((hb.comp V.cf).mul V.cd).mul A.cf).add ((cp.comp V.cf).mul A.cd))
  intro U t
  exact ((hp _).comp t (V.along U t)).mul (A.along U t)

/-- K and J are the full scalar multipliers of the deletion law, for example
K(v) = (1-v) k(v) and J(v) = v j(v). Only the adverse sign of p times the
flux derivative is charged. No conditional density in height is assumed. -/
theorem deletion_transfer (hg : g 0 = 1) (V A : LinkJet e g)
    (W : Config n → ℝ) (hW : Continuous W) (K J p : ℝ → ℝ)
    (hK : Continuous K) (hJ : Continuous J)
    (hp : ∀ x, HasDerivAt p (K x - J x) x)
    (hrest : ∀ U, 0 ≤ J (V.f U) * (W U - A.f U * V.d U)) :
    (∫ U, K (V.f U) * W U ∂linkMeasure n) ≤
      (∫ U, J (V.f U) * W U ∂linkMeasure n) +
      (∫ U, K (V.f U) * (W U - A.f U * V.d U) ∂linkMeasure n) +
      (∫ U, max 0 (-(p (V.f U) * A.d U)) ∂linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have integr (f : Config n → ℝ) (hf : Continuous f) : Integrable f (linkMeasure n) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have it := integr _ ((hK.comp V.cf).mul hW)
  have ib := integr _ ((hJ.comp V.cf).mul hW)
  have ir := integr _ ((hK.comp V.cf).mul (hW.sub (A.cf.mul V.cd)))
  have ia := integr _ (continuous_const.max (((cp.comp V.cf).mul A.cd).neg) :
    Continuous (fun U => max 0 (-(p (V.f U) * A.d U))))
  have ider := integr _ (((((hK.sub hJ).comp V.cf).mul V.cd).mul A.cf).add
    ((cp.comp V.cf).mul A.cd))
  have hz := integral_flux hg V A p (fun x => K x - J x) hp (hK.sub hJ)
  simp only [Function.comp_apply] at it ib ir ider
  rw [← integral_add ib ir, ← integral_add (ib.add'' ir) ia, ← add_zero
      (∫ U, J (V.f U) * W U + K (V.f U) * (W U - A.f U * V.d U) +
        max 0 (-(p (V.f U) * A.d U)) ∂linkMeasure n)]
  conv_rhs => rhs; rw [← hz]
  rw [← integral_add ((ib.add'' ir).add'' ia) ider]
  apply integral_mono it (((ib.add'' ir).add'' ia).add'' ider)
  intro U
  dsimp only
  linarith only [hrest U, le_max_right (0 : ℝ) (-(p (V.f U) * A.d U))]

end
end XuGap.Sprint25

#print axioms XuGap.Sprint25.invFlux_remainder
#print axioms XuGap.Sprint25.integral_flux
#print axioms XuGap.Sprint25.deletion_transfer
