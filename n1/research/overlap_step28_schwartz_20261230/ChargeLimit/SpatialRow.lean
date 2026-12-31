import ChargeLimit.SpatialChart

/-! From invariance of the ordered numbers under spatial rotations
to invariance of all vacuum words. Only a constant real change of
variables on positive heights is needed after analytic uniqueness. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Rotation
open Physical Physical.Frames Ordered
variable {k : ℕ} {A : Spin} {D : Data}

def Isotropic (D : Data) : Prop :=
  ∀ (A : Spin), SpatialSpin A → ∀ {k} (l : Fin k → Paper.Field),
    ∀ x ∈ chamber k, D.point l x = ∑ r, matrix A l r * D.point r (L A ∘ x)

lemma Isotropic.extend (he : Isotropic D) (hd : Ordered.Regular D) (h : SpatialSpin A)
    (l : Fin k → Paper.Field) {z : ComplexPoints k} (hz : z ∈ tube k) :
    D.extension l z = ∑ r, matrix A l r * D.extension r (spatial A z) := by
  refine line_identity (tube_open k) (fun _ hx => interpolate_tube hz hx)
    (hd.provides l).1 (B:=fun y => ∑ r, matrix A l r * D.extension r (spatial A y)) ?_ ?_
  · apply DifferentiableOn.fun_sum
    intro r _
    exact ((hd.provides r).1.comp (spatial_diff A).differentiableOn
      (fun _ hx => h.tube hx)).const_mul _
  intro x hx
  have hp := (chamber_iff _).mpr hx
  have hq : L A ∘ x ∈ chamber k := by
    intro i j hij
    simp only [Function.comp_apply,h.time]
    exact hp i j hij
  rw [← point_eq hd _ hp,he A h l x hp,h.slice]
  simp only [point_eq hd _ hq]

def onPoints (k : ℕ) (A : Spin) : Points k ≃L[ℝ] Points k :=
  ContinuousLinearEquiv.piCongrRight (fun _ => L A)

lemma points_preserving (k : ℕ) (A : Spin) : MeasurePreserving (onPoints k A) volume volume :=
  volume_preserving_pi (f:=fun _ : Fin k => ⇑(L A)) (fun _ => lorentz_volume _)

lemma Isotropic.smeared (he : Isotropic D) (hd : Ordered.Regular D) (h : SpatialSpin A)
    (l : Fin k → Paper.Field) (f : Fin k → Test) {t : ℝ} (ht : 0 < t) :
    D.smeared l f t = ∑ r, matrix A l r * D.smeared r (acted A f) t := by
  let g := fun r x => packet (acted A f) x * D.extension r (shifted t x)
  have hp := points_preserving k A
  have hi (r : Fin k → Paper.Field) : Integrable (g r ∘ onPoints k A) :=
    hp.integrable_comp_of_integrable ((hd.boundary r (acted A f)).1 t ht)
  have eq (r : Fin k → Paper.Field) :
      matrix A l r * D.smeared r (acted A f) t =
        ∫ x, matrix A l r * (g r ∘ onPoints k A) x := by
    rw [integral_const_mul,Function.comp_def,
      hp.integral_comp (onPoints k A).toHomeomorph.measurableEmbedding (g r)]
    rfl
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun r _ => (hi r).const_mul (matrix A l r)),Data.smeared]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [he.extend hd h l (shifted_inside ht x),h.height,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  change _ = matrix A l r * (packet (acted A f) (L A ∘ x) * D.extension r (shifted t (L A ∘ x)))
  simp only [packet,acted_apply,Function.comp_apply,inverse]
  ring

theorem Isotropic.row (he : Isotropic D) (hd : Ordered.Regular D) (h : SpatialSpin A) :
    GNS.RowInvariant D.moment 0 A := by
  rw [row_iff]
  intro n l f
  refine tendsto_nhds_unique_of_eventuallyEq (hd.boundary l f).2
    (tendsto_finsetSum _ fun r _ =>
      ((hd.boundary r (acted A f)).2.const_mul (matrix A l r))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact he.smeared hd h l f ht

end ChargeLimit.Rotation
