import D4Bridge.FluxParts

/-! It suffices to test the ordinary rotation flux on closed insertions. A limit in each spectator and a nonzero normalization recover a primitive in the original space. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {I V : Type} [AddCommGroup V] [Module ℂ V]
    (P₀ : Separated I V) (q : Module.End ℂ V)
variable {T : Type} [AddCommGroup T] [Module ℂ T]

theorem flux_exact (R : RotationFields V) (D : RotationTests T) {L : AnnularPair T V I}
    {r : ℕ → ℂ} {move : I → I} {c : ℂ} {v : V}
    (nz : ∀ n, r n ≠ 0) (hr : Tendsto r atTop (𝓝 0))
    (step : ∀ i x, P₀.eval i (R.q x) = P₀.eval (move i) x)
    (fit : ∀ h x, L h x ∈ fluxSeries P₀ 1)
    (ward : ∀ h x i, ∀ᶠ n in atTop, L h (R.q x) n i = L h x n (move i))
    (hp : ∀ i, scaledParts r L (R.p i) (D.p i))
    (hd : ∀ i, scaledParts r L (R.d i) (D.d i))
    (hc : c ≠ 0)
    (stress : ∀ i, Tendsto (fun n => R.flux D L n i) atTop (𝓝 (c * P₀.eval i v))) :
    ∃ y, R.q y = v := by
  have a := transposed_pair P₀ R.q step fit ward
  have b := flux_in_range P₀ R D nz hr a hp hd
  have h (i : I) : Tendsto (fun n => R.flux D L n i) atTop (𝓝 (P₀.eval i (c • v))) := by
    rw [map_smul]
    exact stress i
  obtain ⟨y,e⟩ := flux_closed P₀ R.q b h
  exact ⟨c⁻¹ • y,by rw [map_smul,e,inv_smul_smul₀ hc]⟩

#print axioms XuGap.NativeSchwartz.flux_exact
end XuGap.NativeSchwartz
