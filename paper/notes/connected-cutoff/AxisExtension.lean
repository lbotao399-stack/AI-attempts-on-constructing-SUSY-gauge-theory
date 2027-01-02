import AxisIntegral

/-! # One-axis invariant correction of a tempered extension

The averaging increases the weight by two. It keeps the derivative
order, the original values on the specified compact tests and every
existing translation symmetry in the kernel of the coordinate map. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Paper.Occupied
open Filter MeasureTheory Axis
open scoped Topology SchwartzMap
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem axis_extension (φ : E →L[ℝ] ℝ) (v : E)
    (hφ : ∀ x, |φ x| ≤ ‖x‖) (hv : ‖v‖ ≤ 1) (he : φ v = 1)
    {w m : ℕ} {C : ℝ} (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (hC : 0 ≤ C)
    (hb : ∀ f, ‖T f‖ ≤ C * jetSize w m f) (K : Set E)
    (hT : ∀ g : 𝓢(E,ℂ), HasCompactSupport g → tsupport g ⊆ K →
      ∀ t : ℝ, T (orbitTranslate (t • v) g) = T g) :
    ∃ (U : 𝓢(E,ℂ) →L[ℂ] ℂ) (D : ℝ), 0 ≤ D ∧
      (∀ f, ‖U f‖ ≤ D * jetSize (w+2) m f) ∧
      (∀ f : 𝓢(E,ℂ), HasCompactSupport f → tsupport f ⊆ K → U f = T f) ∧
      (∀ (t : ℝ) f, U (orbitTranslate (t • v) f) = U f) ∧
      (∀ z, φ z = 0 → (∀ f, T (orbitTranslate z f) = T f) →
        ∀ f, U (orbitTranslate z f) = U f) := by
  obtain ⟨A,hA,h⟩ := localize_bound φ v hφ hv he w m
  have maj (f : 𝓢(E,ℂ)) (t : ℝ) :
      ‖T (localize φ v t f)‖ ≤ (C*A * jetSize (w+2) m f) * (1+t^2)⁻¹ :=
    (hb _).trans ((mul_le_mul_of_nonneg_left (h t f) hC).trans_eq (by ring))
  have hi (f : 𝓢(E,ℂ)) : Integrable (fun t => T (localize φ v t f)) := by
    refine (integrable_inv_one_add_sq.const_mul (C*A * jetSize (w+2) m f)).mono'
      (T.continuous.comp (localize_continuous φ v f)).aestronglyMeasurable
      (Eventually.of_forall (maj f))
  have ha (f g : 𝓢(E,ℂ)) : average φ v T (f+g) = average φ v T f + average φ v T g := by
    unfold Axis.average
    simp_rw [map_add]
    exact integral_add (hi f) (hi g)
  have hs (c : ℂ) (f : 𝓢(E,ℂ)) : average φ v T (c • f) = c • average φ v T f := by
    unfold Axis.average
    simp_rw [map_smul]
    exact integral_smul _ _
  let D := C*A * Real.pi
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC hA) Real.pi_pos.le
  have hd (f : 𝓢(E,ℂ)) : ‖average φ v T f‖ ≤ D * jetSize (w+2) m f := by
    refine (norm_integral_le_of_norm_le
      (integrable_inv_one_add_sq.const_mul (C*A * jetSize (w+2) m f))
      (Eventually.of_forall (maj f))).trans_eq ?_
    rw [integral_const_mul,integral_univ_inv_one_add_sq]
    unfold D
    ring
  let U : 𝓢(E,ℂ) →L[ℂ] ℂ := SchwartzMap.mkCLMtoNormedSpace (average φ v T) ha hs
    ⟨Finset.Iic (w+2,m),D,hD,hd⟩
  exact ⟨U,D,hD,hd,average_agrees φ v T he hT,fun t f => average_translation φ v T f t,
    average_preserves φ v T⟩

end
end Paper.Occupied
