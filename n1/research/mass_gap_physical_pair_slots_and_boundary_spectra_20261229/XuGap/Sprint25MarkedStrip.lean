import XuGap.Sprint25Quartet
import XuGap.Sprint25ClosedStrip

/-!
Closed strips for the undivided one-mark measure, inside a localized
rank-four chart. A spectral atom or a flat fiber is never discarded.
-/
namespace XuGap.Sprint25
open MeasureTheory Set
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n : ℕ} {e : Link n} {g : ℝ → SU2}

/-- Attach the literal one-mark factor to the deletion weight. -/
def mark (V W : LinkJet e g) : LinkJet e g where
  f U := (1 - V.f U) * W.f U
  d U := (0 - V.d U) * W.f U + (1 - V.f U) * W.d U
  cf := (continuous_const.sub V.cf).mul W.cf
  cd := ((continuous_const.sub V.cd).mul W.cf).add ((continuous_const.sub V.cf).mul W.cd)
  along U t := ((hasDerivAt_const t (1:ℝ)).sub (V.along U t)).mul (W.along U t)

/-- The part uncharged by the regularized inverse slope stays on the original
closed strip. No width enlargement or discarded atoms. -/
theorem regularized_strip (hg : g 0 = 1) (V M S : LinkJet e g)
    (hv : ∀ U, 0 ≤ V.f U) (hm : ∀ U, 0 ≤ M.f U) (hs : S.f = V.d)
    (r : ℝ) (hr : 0 < r) (a b : ℝ) (hab : a ≤ b) :
    (∫ U in V.f ⁻¹' Icc a b, M.f U ∂linkMeasure n) ≤
      (∫ U in V.f ⁻¹' Icc a b, M.f U * r / (V.d U * V.d U + r) ∂linkMeasure n) +
      (b-a) * ∫ U, max 0 (-(invFlux M S r hr).d U) ∂linkMeasure n := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  let A := invFlux M S r hr
  have hflow (U : Config n) : 0 ≤ V.d U * A.f U := by
    simp only [A, invFlux, hs, ← mul_div_assoc]
    rw [show V.d U * (M.f U * V.d U) = M.f U * (V.d U * V.d U) by ring]
    exact div_nonneg (mul_nonneg (hm U) (mul_self_nonneg _))
      (add_nonneg (mul_self_nonneg _) hr.le)
  have hrem (U : Config n) :
      M.f U * r / (V.d U * V.d U + r) = M.f U - V.d U * A.f U := by
    rw [mul_comm (V.d U) (A.f U)]
    simpa only [hs] using (invFlux_remainder M S r hr U).symm
  have im := M.cf.integrable_of_hasCompactSupport (μ := linkMeasure n)
    (HasCompactSupport.of_compactSpace _)
  have ia := (V.cd.mul A.cf).integrable_of_hasCompactSupport (μ := linkMeasure n)
    (HasCompactSupport.of_compactSpace _)
  simp only [hrem]
  rw [integral_sub im.integrableOn ia.integrableOn]
  have h := closed_strip hg V A hv hflow a b hab
  unfold A at *
  linarith only [h]

variable [NeZero n]

theorem quartet_marked_strip (hg : g 0 = 1) (β d r : ℝ) (hr : 0 < r) (hd : d ≤ 1)
    (hZ : 0 < (denominator (n := n) β 0).re)
    (χ : Config n → ℝ) (hχ : ∀ U, 0 ≤ χ U)
    (spec : Config n → Fin (3*n^4-1) → ℝ)
    (V W S : LinkJet e g) (hs : S.f = V.d) (hv : ∀ U, 0 ≤ V.f U)
    (hw : W.f = deletion β χ spec)
    (hc : ∀ U, χ U ≠ 0 → Nonempty (QuartetAt U (V.f U) d (spec U)))
    (a b : ℝ) (hab : a ≤ b) :
    (∫ U in V.f ⁻¹' Icc a b, (1 - V.f U) * deletion β χ spec U ∂linkMeasure n) ≤
      (∫ U in V.f ⁻¹' Icc a b,
        (1 - V.f U) * deletion β χ spec U * r / (V.d U * V.d U + r) ∂linkMeasure n) +
      (b-a) * ∫ U, max 0 (-(invFlux (mark V W) S r hr).d U) ∂linkMeasure n := by
  have hm (U : Config n) : 0 ≤ (mark V W).f U := by
    simp only [mark, hw]
    by_cases hu : χ U = 0
    · simp [deletion, hu]
    obtain ⟨q⟩ := hc U hu
    exact mul_nonneg (sub_nonneg.mpr (q.low.2.trans hd)) <|
      div_nonneg (mul_nonneg (mul_nonneg (hχ U) (gauge_nonneg β U))
        (Finset.prod_nonneg fun i _ => q.low.1.trans (q.low.2.trans (q.high i).1.le))) hZ.le
  rw [← hw]
  exact regularized_strip hg V (mark V W) S hv hm hs r hr a b hab

end
end XuGap.Sprint25
#print axioms XuGap.Sprint25.regularized_strip
#print axioms XuGap.Sprint25.quartet_marked_strip
