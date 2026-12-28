import D4Bridge.CurlGap

/-! A common cost for all relative radii. At each radius the energy
threshold can be chosen independently. No condition is imposed at radius zero. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {o : H} {a b : ℝ}
    {X Y : ℝ → ℝ → H →L[ℂ] H}

def fixedRadius (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : ℝ) : Submodule ℂ (ℝ → ℝ → H →L[ℂ] H) where
  carrier := {W | ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∀ᶠ E in 𝓝[>] (0:ℝ), ‖W E s‖ ≤ K*E^a*s^b}
  zero_mem' := by
    refine ⟨0,le_rfl,fun s _ _ => ?_⟩
    simp
  add_mem' := by
    rintro A B ⟨K,hK,k⟩ ⟨L,hL,l⟩
    refine ⟨K+L,add_nonneg hK hL,fun s hs hu => ?_⟩
    filter_upwards [k s hs hu,l s hs hu] with E h₁ h₂
    simp only [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  smul_mem' := by
    rintro c A ⟨K,hK,k⟩
    refine ⟨‖c‖*K,mul_nonneg (norm_nonneg _) hK,fun s hs hu => ?_⟩
    filter_upwards [k s hs hu] with E h
    simp only [Pi.smul_apply]
    rw [norm_smul c (A E s)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (norm_nonneg c)

theorem fixed_transfer (h : X ∈ fixedRadius H a b) {K : ℝ} (hK : 0 ≤ K)
    (k : ∀ E : ℝ, 0 < E → E ≤ 1/8 → ∀ s : ℝ, 0 < s → s ≤ 1 →
      ‖Y E s‖ ≤ K*‖X E s‖) :
    Y ∈ fixedRadius H a b := by
  obtain ⟨L,hL,l⟩ := h
  refine ⟨K*L,mul_nonneg hK hL,fun s hs hu => ?_⟩
  filter_upwards [low_energy,l s hs hu] with E he hb
  apply (k E he.1 he.2 s hs hu).trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hK

theorem fixed_eq (h : X ∈ fixedRadius H a b)
    (k : ∀ E : ℝ, 0 < E → E ≤ 1/8 → ∀ s : ℝ, 0 < s → s ≤ 1 →
      X E s = Y E s) : Y ∈ fixedRadius H a b := by
  apply fixed_transfer h zero_le_one
  intro E he hu s hs ht
  rw [one_mul,k E he hu s hs ht]

#print axioms XuGap.NativeSchwartz.fixedRadius
#print axioms XuGap.NativeSchwartz.fixed_transfer
#print axioms XuGap.NativeSchwartz.fixed_eq
end XuGap.NativeSchwartz
