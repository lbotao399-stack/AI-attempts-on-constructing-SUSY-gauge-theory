import D4Bridge.PartnerTest

/-! A sufficient estimate for the explicit insertion follows from fixed-shape estimates with ordinary vanishing remainders. Neither inverse powers nor a uniform rate are used. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {I V T : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T] (R : RotationFields V) (D : RotationTests T)
    {L : AnnularPair T V I} {r : ℕ → ℂ} {move : I → I}
theorem partner_estimate (P₀ : Separated I V)
    (hr : Tendsto r atTop (𝓝 0)) (fit : ∀ h v, L h v ∈ fluxSeries P₀ 1) :
    partnerFlux R D L (weightPair r L) ∈ fluxSeries P₀ 1 := by
  have e (h : T) (v : V) : throughFlux P₀ 1 L h v = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (fit h v)
  have f (h : T) (v : V) : throughFlux P₀ 1 (weightPair r L) h v = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (flux_scale P₀ 1 (fit h v) hr)
  apply (Submodule.Quotient.mk_eq_zero _).mp
  rw [← Submodule.mkQ_apply,← partner_transport R D L (weightPair r L)
    (throughFlux P₀ 1 L) (throughFlux P₀ 1 (weightPair r L)) _
    (through_read P₀ 1 L) (through_read P₀ 1 (weightPair r L))]
  simp only [partnerFlux,partnerRow,partnerCurls,e,f,sub_zero,neg_zero,add_zero]

#print axioms XuGap.NativeSchwartz.partner_estimate
end XuGap.NativeSchwartz
