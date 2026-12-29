import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection

/-!
A simultaneous least-cost observer dual. The observable is allowed to have
dependent rows. The proof only splits a map onto its own range.
-/

noncomputable section
namespace XuGap.Sprint07
open LinearMap
open scoped InnerProductSpace

variable {𝕜 E Y U V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [FiniteDimensional 𝕜 U]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

omit [FiniteDimensional 𝕜 Y] in
/-- A section on the image, extended by zero on its orthogonal complement.
Only the composite is asserted to be a contraction. -/
theorem rangeSection (A : E →ₗ[𝕜] Y) :
    ∃ s : Y →ₗ[𝕜] E, (∀ x, A (s (A x)) = A x) ∧ (∀ y, ‖A (s y)‖ ≤ ‖y‖) := by
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have h : ∀ v : range A, A (g v) = (v : Y) := fun v =>
    congrArg Subtype.val (LinearMap.congr_fun hg v)
  let P := (range A).orthogonalProjection
  refine ⟨g.comp P.toLinearMap, ?_, ?_⟩
  · intro x
    change A (g (P (A x))) = A x
    rw [h]
    exact Submodule.orthogonalProjection_eq_self_iff.mpr ⟨x, rfl⟩
  · intro y
    change ‖A (g (P y))‖ ≤ ‖y‖
    rw [h]
    exact (P.le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg _) (range A).orthogonalProjection_norm_le)

/-- Representation of every deficit direction by one observed row and one
gain vector. The latter has the least norm among all such representations,
even those using a different observed row for each direction. -/
theorem leastDual (B : E →ₗ[𝕜] Y) (L : E →ₗ[𝕜] U) (R : E →ₗ[𝕜] V)
    (h : ∀ x, B x = 0 → ‖L x‖ ≤ ‖R x‖) :
    ∃ (Z : U →ₗ[𝕜] Y) (K : U →ₗ[𝕜] V), ∀ w,
      adjoint L w = adjoint B (Z w) + adjoint R (K w) ∧ ‖K w‖ ≤ ‖w‖ ∧
      ∀ (y : Y) (v : V), adjoint L w = adjoint B y + adjoint R v → ‖K w‖ ≤ ‖v‖ := by
  obtain ⟨s, hs, hs'⟩ := rangeSection (R.comp (ker B).subtype)
  let S := (ker B).subtype.comp s
  have hS (v) : B (S v) = 0 := (s v).property
  have hSr (v) : ‖R (S v)‖ ≤ ‖v‖ := hs' v
  let A := L.comp S
  have hA (x) (hx : B x = 0) : L x = A (R x) := by
    have he : R (S (R x)) = R x := hs ⟨x, hx⟩
    have hz := h (x - S (R x)) (by rw [map_sub, hx, hS, sub_self])
    rw [map_sub, map_sub, he, sub_self, norm_zero] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))
  obtain ⟨t, ht, _⟩ := rangeSection B
  let C := (L - A.comp R).comp t
  have eqn : L = C.comp B + A.comp R := by
    ext x
    have hx := hA (x - t (B x)) (by rw [map_sub, ht, sub_self])
    rw [map_sub, map_sub, map_sub] at hx
    change L x = L (t (B x)) - A (R (t (B x))) + A (R x)
    rw [sub_eq_iff_eq_add.mp hx]
    abel
  refine ⟨adjoint C, adjoint A, fun w => ?_⟩
  have test (v : V) : ⟪adjoint A w, v⟫_𝕜 = ⟪w, L (S v)⟫_𝕜 :=
    adjoint_inner_left A v w
  have compare (c : ℝ) (hc : ∀ v : V, RCLike.re ⟪w, L (S v)⟫_𝕜 ≤ c * ‖v‖)
      (hc0 : 0 ≤ c) : ‖adjoint A w‖ ≤ c := by
    by_cases hz : ‖adjoint A w‖ = 0
    · exact hz.le.trans hc0
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    rw [← inner_self_eq_norm_mul_norm (𝕜 := 𝕜), test]
    exact hc _
  refine ⟨?_, compare _ (fun v => ?_) (norm_nonneg w), ?_⟩
  · rw [eqn, map_add, adjoint_comp C B, adjoint_comp A R]
    rfl
  · exact (re_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((h _ (hS v)).trans (hSr v)) (norm_nonneg _))
  · intro y v hv
    apply compare _ _ (norm_nonneg v)
    intro u
    rw [← adjoint_inner_left, hv, inner_add_left, adjoint_inner_left,
      adjoint_inner_left, hS, inner_zero_right, zero_add]
    exact (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hSr u) (norm_nonneg _))

/-- Pointwise witnesses already imply the primal estimate. They need not
be linear or selected measurably. -/
theorem kernelBoundOfDual (B : E →ₗ[𝕜] Y) (L : E →ₗ[𝕜] U) (R : E →ₗ[𝕜] V)
    (h : ∀ w, ∃ y v, adjoint L w = adjoint B y + adjoint R v ∧ ‖v‖ ≤ ‖w‖)
    (x : E) (hx : B x = 0) : ‖L x‖ ≤ ‖R x‖ := by
  obtain ⟨y, v, hv, hv'⟩ := h (L x)
  by_cases hz : ‖L x‖ = 0
  · exact hz.le.trans (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  rw [← inner_self_eq_norm_mul_norm (𝕜 := 𝕜), ← adjoint_inner_left L, hv,
    inner_add_left, adjoint_inner_left, adjoint_inner_left, hx, inner_zero_right, zero_add]
  exact (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv' (norm_nonneg _))

end XuGap.Sprint07

#print axioms XuGap.Sprint07.rangeSection
#print axioms XuGap.Sprint07.leastDual
#print axioms XuGap.Sprint07.kernelBoundOfDual
