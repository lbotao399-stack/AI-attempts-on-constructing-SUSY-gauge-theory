import ChargeLimit.DyadicCauchy

/-! The boundary distribution is characterized on compact frequencies
by one interior slice. The characterization applies at every positive
height with the exponential compensation of HeatPairing. -/
noncomputable section
open Paper Filter Complex Metric
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ}

def Boundary (H : ComplexPoints k → ℂ) (F : Functional k) : Prop :=
  ∀ φ : 𝓢(Bundle k,ℂ), ∀ hφ : HasCompactSupport (⇑φ), F φ = initial H hφ

lemma eventual_window {φ : 𝓢(Bundle k,ℂ)} (hc : HasCompactSupport (⇑φ)) :
    ∀ᶠ n in atTop, radial (window k) φ (height n) = φ := by
  obtain ⟨R,hR⟩ := hc.isCompact.exists_bound_of_continuousOn (f:=id) continuousOn_id
  have ht := height_tend.mul_const R
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with n hn
  ext x
  rw [radial_apply]
  by_cases hx : φ x = 0
  · rw [hx,mul_zero]
  have he : height n • x ∈ closedBall 0 (Physical.unitBump (Bundle k)).rIn := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (height_pos n).le]
    exact (mul_le_mul_of_nonneg_left (hR x (subset_tsupport _ hx)) (height_pos n).le).trans hn
  have hw : window k (height n • x) = 1 :=
    (congrArg ofReal ((Physical.unitBump _).one_of_mem_closedBall he)).trans ofReal_one
  rw [hw,one_mul]

theorem Bound.exists_boundary (h : Bound H N C) : ∃ F, Boundary H F := by
  obtain ⟨F,hF⟩ := h.boundary
  refine ⟨F,fun φ hφ => tendsto_nhds_unique (hF φ) (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventual_window hφ] with n hn
  rw [h.partial_apply]
  exact initial_congr hn.symm

lemma compact_induction {P : 𝓢(Bundle k,ℂ) → Prop} (hc : IsClosed {φ | P φ})
    (h : ∀ φ : 𝓢(Bundle k,ℂ), HasCompactSupport (⇑φ) → P φ) (φ : 𝓢(Bundle k,ℂ)) : P φ := by
  apply hc.mem_of_tendsto (radial_limit (window_one k).self_of_nhds φ)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h _ (radial_compact (compact_window _) φ (ne_of_gt ht))

theorem Boundary.unique {F G : Functional k} (hf : Boundary H F) (hg : Boundary H G) : F = G := by
  ext1 φ
  exact compact_induction (P:=fun ψ => F ψ = G ψ) (isClosed_eq F.continuous G.continuous)
    (fun ψ h => (hf _ h).trans (hg _ h).symm) φ

end ChargeLimit.Heat
