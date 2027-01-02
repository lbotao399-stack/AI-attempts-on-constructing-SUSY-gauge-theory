import HiddenFactored

/-! # The six face centers as a test for the sharp marginal -/
namespace Paper.Occupied
open ConnectedCutoff MeasureTheory
open scoped ContDiff Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} {x : Lattice N} {p q : Lattice (N*2) × Fin 4 × Fin 4}

/-- The center of an affected plaquette is the unique link multiplier
bringing that plaquette to the identity. The two orientations have
different centers. -/
theorem hidden_center_exists (U : GaugeField (N*2)) (hp : p ∈ hiddenFaces x) :
    ∃ a : SU2, ∀ g : SU2, size (plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2) =
      size (g*a⁻¹) := by
  rcases hiddenMove_face_action U hp with h|h
  · exact ⟨(plaquette U p.1 p.2.1 p.2.2)⁻¹,fun g => by rw [h,inv_inv]⟩
  · let A := U (p.1,p.2.2)
    let P := plaquette U p.1 p.2.1 p.2.2
    refine ⟨A⁻¹*P*A,fun g => ?_⟩
    rw [h]
    change size (P * (A * g⁻¹ * A⁻¹)) = _
    rw [show P * (A * g⁻¹ * A⁻¹) = A * (g * (A⁻¹*P*A)⁻¹)⁻¹ * A⁻¹ by group,
      size_conj,size_inv]

theorem hidden_center_unique {a b : SU2}
    (h : ∀ g : SU2, size (g*a⁻¹) = size (g*b⁻¹)) : a = b := by
  have he := h a
  rw [mul_inv_cancel] at he
  have e : a*b⁻¹ = 1 := by
    apply Subtype.ext
    exact sub_eq_zero.mp (norm_eq_zero.mp (show size (a*b⁻¹) = 0 from
      he.symm.trans (by simp [size])))
  exact mul_inv_eq_one.mp e

theorem hidden_star_disjoint (β t : ℝ) {w : SU2 → ℝ} (hs : ∀ g, w g ≠ 0 → size g ≤ t)
    (U : GaugeField (N*2)) (hp : p ∈ hiddenFaces x) (hq : q ∈ hiddenFaces x)
    {a b : SU2}
    (ha : ∀ g, size (plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2) = size (g*a⁻¹))
    (hb : ∀ g, size (plaquette (hiddenMove x g U) q.1 q.2.1 q.2.2) = size (g*b⁻¹))
    (hd : 2*t < size (a*b⁻¹)) :
    starRatio β w x U = 0 := by
  have hz (g : SU2) : hiddenStar β w x (hiddenMove x g U) = 0 := by
    by_contra h
    have hface (r) (hr : r ∈ hiddenFaces x) :
        size (plaquette (hiddenMove x g U) r.1 r.2.1 r.2.2) ≤ t := by
      apply hs
      intro k
      apply h
      unfold hiddenStar
      apply Finset.prod_eq_zero hr
      rw [hiddenWeight,k,mul_zero]
    have hu := hface p hp
    have hv := hface q hq
    have he := size_mul (g*a⁻¹)⁻¹ (g*b⁻¹)
    rw [show (g*a⁻¹)⁻¹ * (g*b⁻¹) = a*b⁻¹ by group,size_inv] at he
    rw [ha g] at hu
    rw [hb g] at hv
    linarith only [hd,he,hu,hv]
  simp only [starRatio,hiddenStarMean,hz,integral_zero,zero_div]

theorem starRatio_flat (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) (U : GaugeField (N*2))
    (h : ∀ p ∈ hiddenFaces x, plaquette U p.1 p.2.1 p.2.2 = 1) :
    starRatio β w x U = 1 := by
  rw [starRatio,hiddenStarMean_flat β hw U h,div_self (hiddenSix_smooth β hw).2.ne']

theorem starRatio_flat_sharp {t : ℝ} (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (ht : 0 < t) (U : GaugeField (N*2))
    (h : ∀ p ∈ hiddenFaces x, plaquette U p.1 p.2.1 p.2.2 = 1) :
    starRatio 0 (actionCutoff t b f) x U = 1 := by
  have hh (g : SU2) : hiddenStar 0 (actionCutoff t b f) x (hiddenMove x g U) =
      hiddenWeight 0 (actionCutoff t b f) g ^ 6 := by
    rw [← hiddenFaces_card_eq x,← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    have he := hiddenMove_face_size_flat U hp (h p hp) g
    have he' := congrArg (fun t : ℝ => t^2) he
    change size (plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2) ^ 2 = size g ^ 2 at he'
    rw [← port_chord,← port_chord,YM.CF.SU.group.chord_price,YM.CF.SU.group.chord_price,
      port_price,port_price] at he'
    have htr : (Matrix.trace (plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2).val).re =
        (Matrix.trace g.val).re := by linarith only [he']
    simp only [hiddenWeight,actionCutoff,htr,he]
  simp only [starRatio,hiddenStarMean,hh,div_self (hiddenSix_sharp b hf ht).2.ne']

end
end Paper.Occupied
