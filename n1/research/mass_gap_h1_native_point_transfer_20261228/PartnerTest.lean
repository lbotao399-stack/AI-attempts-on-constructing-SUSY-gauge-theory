import D4Bridge.PartnerParts

/-! One combination of odd measurements suffices. Its value at a moved spectator agrees exactly with the stress flux after discarding a spectator-dependent finite prefix. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {I V T : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T] (R : RotationFields V) (D : RotationTests T)
    {L : AnnularPair T V I} {r : ℕ → ℂ} {move : I → I}
theorem partner_test (nz : ∀ n, r n ≠ 0)
    (hq : ∀ h v i, ∀ᶠ n in atTop, L h (R.q v) n i = L h v n (move i))
    (hp : ∀ i, scaledParts r L (R.p i) (D.p i))
    (hd : ∀ i, scaledParts r L (R.d i) (D.d i)) (i : I) :
    ∀ᶠ n in atTop, R.flux D L n i = partnerFlux R D L (weightPair r L) n (move i) := by
  suffices a : (shellNull I).mkQ (R.flux D L) =
         moveGerm move (partnerFlux R D L (weightPair r L)) from
    (germ_eq _ (fun n k => partnerFlux R D L (weightPair r L) n (move k))).mp a i
  rw [← germ_flux]
  rw [partner_identity R D _ (shellGerm (weightPair r⁻¹ L))
    (fun j => germ_lower nz (hp j)) (fun j => germ_lower nz (hd j))
    (shellGerm (weightPair r L)) (fun j => germ_upper (hp j)) (fun j => germ_upper (hd j))]
  exact partner_transport R D L (weightPair r L) _ _ _
    (germ_dotted R hq) (germ_dotted_weight R r hq)

theorem partner_exact (P₀ : Separated I V) {v : V} {c : ℂ}
    (nz : ∀ n, r n ≠ 0) (step : ∀ i x, P₀.eval i (R.q x) = P₀.eval (move i) x)
    (hq : ∀ h v i, ∀ᶠ n in atTop, L h (R.q v) n i = L h v n (move i))
    (hp : ∀ i, scaledParts r L (R.p i) (D.p i))
    (hd : ∀ i, scaledParts r L (R.d i) (D.d i))
    (fit : partnerFlux R D L (weightPair r L) ∈ fluxSeries P₀ 1)
    (hc : c ≠ 0)
    (stress : ∀ i, Tendsto (fun n => R.flux D L n i) atTop (𝓝 (c * P₀.eval i v))) :
    ∃ z, R.q z = v := by
  have u := flux_transpose P₀ R.q step fit
  have e (i : I) : Tendsto (fun n => partnerFlux R D L (weightPair r L) n (move i)) atTop
      (𝓝 (P₀.eval i (c • v))) := by
    rw [map_smul]
    exact (stress i).congr' (partner_test R D nz hq hp hd i)
  obtain ⟨z,a⟩ := flux_closed P₀ R.q u e
  exact ⟨c⁻¹ • z,by rw [map_smul,a,inv_smul_smul₀ hc]⟩

#print axioms XuGap.NativeSchwartz.partner_test
#print axioms XuGap.NativeSchwartz.partner_exact
end XuGap.NativeSchwartz
