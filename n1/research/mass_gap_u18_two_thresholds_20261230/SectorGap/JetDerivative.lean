import SectorGap.JetPartial

/-!
# Swapping adjacent covariant derivatives

The remainder is exactly curvature acting on the tail. Covariant
derivatives of the remainder distribute over the cross product,
so each such term has fewer derivatives on the fermion.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
open scoped ContDiff
namespace SectorGap.LocalOrder.Jets

variable (Φ : Smooth) {v w : Field}

theorem cov_add (μ : Fin 4) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    Φ.cov μ (v+w) = Φ.cov μ v + Φ.cov μ w := by
  have t := partial_sum μ hv hw
  funext x
  change partialD μ (fun y => v y + w y) x + crossL (Φ.pot μ x) (v x + w x) =
    (partialD μ v x + crossL (Φ.pot μ x) (v x)) +
      (partialD μ w x + crossL (Φ.pot μ x) (w x))
  rw [t,map_add]
  exact add_add_add_comm _ _ _ _

theorem covs_add (ds : List (Fin 4)) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    Φ.covs ds (v+w) = Φ.covs ds v + Φ.covs ds w := by
  induction ds with
  | nil => rfl
  | cons μ ds ih =>
    change Φ.cov μ (Φ.covs ds (v+w)) = Φ.cov μ (Φ.covs ds v) + Φ.cov μ (Φ.covs ds w)
    rw [ih,cov_add Φ μ (covs_smooth Φ ds hv) (covs_smooth Φ ds hw)]

theorem cov_cross (μ : Fin 4) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    Φ.cov μ (fun x => cross (v x) (w x)) =
      (fun x => cross (Φ.cov μ v x) (w x)) + (fun x => cross (v x) (Φ.cov μ w x)) := by
  funext x
  simp only [Smooth.cov,partial_cross μ hv hw,Pi.add_apply,jacobi (Φ.pot μ x) (v x) (w x)]
  change _ = bilinear (_ + _) _ + bilinear _ (_ + _)
  rw [map_add,ContinuousLinearMap.add_apply,map_add]
  change _ = (cross (partialD μ v x) (w x) + cross (cross (Φ.pot μ x) (v x)) (w x)) +
    (cross (v x) (partialD μ w x) + cross (v x) (cross (Φ.pot μ x) (w x)))
  abel

private theorem swap_algebra (a b c d f g v : Vector) :
    cross a g + cross c v + cross b (f + cross a v) =
      cross b f + cross d v + cross a (g + cross b v) + cross (c - d + cross b a) v := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

theorem cov_swap (μ ν : Fin 4) (hv : ContDiff ℝ ∞ v) :
    Φ.cov μ (Φ.cov ν v) = Φ.cov ν (Φ.cov μ v) +
      (fun x => cross (Φ.curvature μ ν x) (v x)) := by
  funext x
  simp only [Smooth.cov,Smooth.curvature,Pi.add_apply]
  have form (k : Fin 4) : Φ.cov k v = fun t => partialD k v t + cross (Φ.pot k t) (v t) := rfl
  rw [form μ,form ν,partial_sum μ (partialD_smooth ν hv) (cross_smooth (pot_smooth Φ ν) hv),
    partial_sum ν (partialD_smooth μ hv) (cross_smooth (pot_smooth Φ μ) hv),
    partial_swap μ ν hv,partial_cross μ (pot_smooth Φ ν) hv,
    partial_cross ν (pot_smooth Φ μ) hv]
  simp only [add_assoc]
  congr 1
  simpa only [add_assoc] using swap_algebra (Φ.pot ν x) (Φ.pot μ x)
    (partialD μ (Φ.pot ν) x) (partialD ν (Φ.pot μ) x) (partialD ν v x) (partialD μ v x) (v x)

theorem covs_append (ds es : List (Fin 4)) (v : Field) :
    Φ.covs (ds ++ es) v = Φ.covs ds (Φ.covs es v) := by
  simp [Smooth.covs]

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.covs_add
#print axioms SectorGap.LocalOrder.Jets.cov_cross
#print axioms SectorGap.LocalOrder.Jets.cov_swap
