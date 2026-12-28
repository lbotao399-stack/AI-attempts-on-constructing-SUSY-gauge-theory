import D4Bridge.FluxReading

/-! The first change of variables introduces the inverse radius. The second uses the original readout. Both identities hold eventually for each spectator. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {I V : Type} [AddCommGroup V] [Module ℂ V]
    (P₀ : Separated I V) (q : Module.End ℂ V)
variable {T : Type} [AddCommGroup T] [Module ℂ T]

variable {r : ℕ → ℂ} {L : AnnularPair T V I} {b : Module.End ℂ V} {D : Module.End ℂ T}

def scaledParts (r : ℕ → ℂ) (L : AnnularPair T V I) (b : Module.End ℂ V) (D : Module.End ℂ T) :=
  ∀ h v i, ∀ᶠ n in atTop, r n * L h (b v) n i = -L (D h) v n i

theorem flux_upper_parts (hp : scaledParts r L b D) (h : T) (v : V) :
    throughFlux P₀ q (weightPair r L) h (b v) = -throughFlux P₀ q L (D h) v := by
  rw [through_read,through_read,← map_neg]
  exact flux_readout P₀ q (hp h v)

theorem flux_lower_parts (nz : ∀ n, r n ≠ 0) (hp : scaledParts r L b D) (h : T) (v : V) :
    throughFlux P₀ q L h (b v) = -throughFlux P₀ q (weightPair r⁻¹ L) (D h) v := by
  rw [through_read,through_read,← map_neg]
  apply flux_readout
  intro i
  filter_upwards [hp h v i] with n e
  change L h (b v) n i = -((r n)⁻¹ * L (D h) v n i)
  rw [← mul_neg,← e,inv_mul_cancel_left₀ (nz n)]

theorem flux_in_range (R : RotationFields V) (D : RotationTests T)
    (nz : ∀ n, r n ≠ 0) (hr : Tendsto r atTop (𝓝 0))
    (hq : ∀ h v, L h (R.q v) ∈ fluxSeries P₀ R.q)
    (hp : ∀ i, scaledParts r L (R.p i) (D.p i))
    (hd : ∀ i, scaledParts r L (R.d i) (D.d i)) :
    R.flux D L ∈ fluxSeries P₀ R.q := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  rw [← Submodule.mkQ_apply,← through_pair]
  exact flux_cancel R D _ (throughFlux P₀ R.q (weightPair r⁻¹ L))
    (fun h v => (Submodule.Quotient.mk_eq_zero _).mpr (hq h v))
    (fun i => flux_lower_parts P₀ R.q nz (hp i))
    (fun i => flux_lower_parts P₀ R.q nz (hd i))
    (throughFlux P₀ R.q (weightPair r L))
    (fun h v => (Submodule.Quotient.mk_eq_zero _).mpr (flux_scale P₀ R.q (hq h v) hr))
    (fun i => flux_upper_parts P₀ R.q (hp i))
    (fun i => flux_upper_parts P₀ R.q (hd i))

#print axioms XuGap.NativeSchwartz.scaledParts
#print axioms XuGap.NativeSchwartz.flux_upper_parts
#print axioms XuGap.NativeSchwartz.flux_lower_parts
#print axioms XuGap.NativeSchwartz.flux_in_range
end XuGap.NativeSchwartz
