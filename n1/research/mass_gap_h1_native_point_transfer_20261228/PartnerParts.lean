import D4Bridge.PartnerGerms

/-! Both integrations by parts hold for individual germs. Transfer of a single dotted charge holds on the two scales actually occurring in the partner. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {I V T : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T] (R : RotationFields V)
    {L : AnnularPair T V I} {r : ℕ → ℂ} {move : I → I}
variable {b : Module.End ℂ V} {D : Module.End ℂ T}

theorem germ_upper (hp : scaledParts r L b D) (h : T) (v : V) :
    shellGerm (weightPair r L) h (b v) = -shellGerm L (D h) v := by
  rw [germ_read,germ_read,← map_neg]
  exact (germ_eq _ _).2 (hp h v)

theorem germ_lower (nz : ∀ n, r n ≠ 0) (hp : scaledParts r L b D) (h : T) (v : V) :
    shellGerm L h (b v) = -shellGerm (weightPair r⁻¹ L) (D h) v := by
  rw [germ_read,germ_read,← map_neg]
  apply (germ_eq _ _).2
  intro i
  filter_upwards [hp h v i] with n e
  change L h (b v) n i = -((r n)⁻¹ * L (D h) v n i)
  rw [← mul_neg,← e,inv_mul_cancel_left₀ (nz n)]

theorem germ_dotted (hq : ∀ h v i, ∀ᶠ n in atTop, L h (R.q v) n i = L h v n (move i))
    (h : T) (v : V) :
    readVariation R (shellGerm L) h v = moveGerm move (L h v) :=
  (germ_eq _ _).2 (hq h v)

theorem germ_dotted_weight (r : ℕ → ℂ)
    (hq : ∀ h v i, ∀ᶠ n in atTop, L h (R.q v) n i = L h v n (move i))
    (h : T) (v : V) :
    readVariation R (shellGerm (weightPair r L)) h v = moveGerm move (weightPair r L h v) := by
  apply germ_dotted
  intro k w i
  filter_upwards [hq k w i] with n e
  exact congrArg (r n * ·) e

#print axioms XuGap.NativeSchwartz.germ_upper
#print axioms XuGap.NativeSchwartz.germ_lower
#print axioms XuGap.NativeSchwartz.germ_dotted
#print axioms XuGap.NativeSchwartz.germ_dotted_weight
end XuGap.NativeSchwartz
