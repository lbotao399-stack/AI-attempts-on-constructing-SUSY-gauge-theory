import XuGap.SpatialSpectrum

/-!
# Vacuum spatial density bounds, including differences of odd fields

No operator norm continuity in the angle is required. The two
constants here are the norms of the vacuum vectors themselves.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (T : SpatialSpectrum H) {R : ℝ} {v w : H}

def VacuumLocal (R : ℝ) (v w : H) : Prop :=
  ∀ x y, R < ‖y-x‖ →
    ⟪T.U x v,T.U y v⟫_ℂ + ⟪T.U y w,T.U x w⟫_ℂ = 0

def vacuumCost (R : ℝ) (v w : H) :=
  (‖v‖^2 + ‖w‖^2) * (volume.real (Metric.closedBall (0 : Spatial) R) *
    ∫ x, ‖spatialKernel x‖^2)

omit [InnerProductSpace ℂ H] in
theorem vacuumCost_cont (R : ℝ) : Continuous (fun x : H × H => vacuumCost R x.1 x.2) := by
  unfold vacuumCost
  exact ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)).mul continuous_const

omit [InnerProductSpace ℂ H] in
theorem vacuumCost_zero (R : ℝ) : vacuumCost R (0:H) (0:H) = 0 := by
  simp [vacuumCost]

theorem vacuum_pair (v w : H) (x y : Spatial) :
    ‖⟪T.U x v,T.U y v⟫_ℂ + ⟪T.U y w,T.U x w⟫_ℂ‖ ≤ ‖v‖^2 + ‖w‖^2 := by
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_)
  simp only [T.iso,sq,le_refl]

variable [CompleteSpace H] {b : Fin 3 → ℝ} {q : Spatial} {S : Set (ℝ × Spatial)}

theorem SpatialSpectrum.density (h : VacuumLocal T R v w)
    (hS : MeasurableSet S) (hb : ∀ i, 0 < b i)
    (hs : ∀ p ∈ S, ∀ i, |p.2 i - q i| ≤ b i) :
    (T.μ v).real S ≤ vacuumCost R v w * (b 0 * b 1 * b 2) := by
  obtain ⟨hg,hg2⟩ := boxKernel_integrable spatialKernel hb q
  have hc := boxKernel_cont spatialKernel b q
  have hi := odd_spatial_sq (A := fun x => T.U x v) (B := fun x => T.U x w)
    (by positivity : 0 ≤ ‖v‖^2 + ‖w‖^2) h (vacuum_pair T v w) hc hg2
    (spatial_smear_integrable hg (T.cont v) (M := ‖v‖) fun x => (T.iso x v).le)
    (T.cont v)
    (spatial_smear_integrable (spatial_smear_conj hg hc) (T.cont w)
      (M := ‖w‖) fun x => (T.iso x w).le) (T.cont w)
  rw [boxKernel_square spatialKernel hb] at hi
  rw [T.mass _ hS]
  refine (pow_le_pow_left₀ (norm_nonneg _) (T.box hS hb hs v) 2).trans (hi.trans_eq ?_)
  unfold vacuumCost
  ring

end XuGap
