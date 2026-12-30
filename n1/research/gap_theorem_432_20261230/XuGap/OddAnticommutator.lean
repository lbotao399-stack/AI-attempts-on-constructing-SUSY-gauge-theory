import XuGap.SpatialRange

/-!
# Positivity for an odd field on a fixed spectral band

The field and its adjoint act out of the input band into the entire
Hilbert space. Their two vector-valued translates are tested on the
same input. The adjoint term has the reverse order of the two sites.
-/

noncomputable section

open MeasureTheory Real Filter

open scoped InnerProductSpace ComplexConjugate

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def spatialGram (U : Spatial → H) (z : Spatial × Spatial) : ℂ := ⟪U z.1, U z.2⟫_ℂ

theorem spatialGram_integrable {U : Spatial → H} (hu : Integrable U) (cu : Continuous U) :
    Integrable (spatialGram U) (volume.prod volume) :=
  (hu.norm.mul_prod hu.norm).mono'
    ((cu.comp continuous_fst).inner (𝕜 := ℂ) (cu.comp continuous_snd)).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_inner_le_norm _ _)

variable [CompleteSpace H]

theorem spatialGram_mass {U : Spatial → H} (hu : Integrable U) (cu : Continuous U) :
    (∫ z, spatialGram U z ∂volume.prod volume) = ⟪∫ x, U x, ∫ x, U x⟫_ℂ := by
  rw [integral_prod _ (spatialGram_integrable hu cu)]
  change (∫ x, ∫ y, ⟪U x, U y⟫_ℂ) = _
  simp_rw [integral_inner hu]
  calc
    _ = ∫ x, conj ⟪∫ y, U y, U x⟫_ℂ := by simp_rw [inner_conj_symm]
    _ = _ := by rw [integral_conj,integral_inner hu,inner_conj_symm]

theorem odd_positivity {U V : Spatial → H} (hu : Integrable U) (cu : Continuous U)
    (hv : Integrable V) (cv : Continuous V) :
    ‖∫ x, U x‖^2 ≤ ‖∫ z, (spatialGram U z + spatialGram V z.swap) ∂volume.prod volume‖ := by
  have hs : Integrable (fun z : Spatial × Spatial => spatialGram V z.swap)
      (volume.prod volume) := (spatialGram_integrable hv cv).swap
  rw [integral_add (spatialGram_integrable hu cu) hs, integral_prod_swap,
    spatialGram_mass hu cu, spatialGram_mass hv cv]
  refine le_trans ?_ (RCLike.re_le_norm _)
  rw [map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [CompleteSpace H] in
theorem weighted_gram (A B : Spatial → H) (f : Spatial → ℂ) (x y : Spatial) :
    spatialGram (fun t => f t • A t) (x,y) +
    spatialGram (fun t => conj (f t) • B t) (y,x) =
      conj (f x) * f y * (⟪A x,A y⟫_ℂ + ⟪B y,B x⟫_ℂ) := by
  simp only [spatialGram,inner_smul_left,inner_smul_right,starRingEnd_self_apply]
  ring

theorem odd_spatial_sq {A B : Spatial → H} {R C : ℝ} (hC : 0 ≤ C)
    (anti : ∀ x y, R < ‖y-x‖ → ⟪A x,A y⟫_ℂ + ⟪B y,B x⟫_ℂ = 0)
    (bound : ∀ x y, ‖⟪A x,A y⟫_ℂ + ⟪B y,B x⟫_ℂ‖ ≤ C)
    {f : Spatial → ℂ} (hc : Continuous f) (hf : Integrable (fun x => ‖f x‖^2))
    (hu : Integrable (fun x => f x • A x)) (cu : Continuous A)
    (hv : Integrable (fun x => conj (f x) • B x)) (cv : Continuous B) :
    ‖∫ x, f x • A x‖^2 ≤
      C * (volume.real (Metric.closedBall (0 : Spatial) R) * ∫ x, ‖f x‖^2) := by
  refine (odd_positivity hu (hc.smul cu) hv (hc.star.smul cv)).trans
    (finite_range_bound R C hC hc hf ?_ ?_)
  · intro x y h
    change spatialGram _ (x,y) + spatialGram _ (y,x) = 0
    rw [weighted_gram, anti x y h, mul_zero]
  · intro x y
    change ‖spatialGram _ (x,y) + spatialGram _ (y,x)‖ ≤ _
    rw [weighted_gram, norm_mul, norm_mul, RCLike.norm_conj, mul_comm C]
    exact mul_le_mul_of_nonneg_left (bound _ _) (by positivity)

end XuGap
