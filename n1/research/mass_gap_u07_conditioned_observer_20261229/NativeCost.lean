import PairObserver.RealGraph
import PairObserver.Displacement

/-! The anchored oscillation bound at actual distinct heights on every occupied subset, including the original true kernel. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)
variable [Fintype L] {s u V : ℝ}

include ha

theorem Catalog.native_joint
    (T : (I : Finset L) → Matrix (↥I × Fin 2) (Slot n) ℂ)
    (hu : 0 ≤ u)
    (h : ∀ I, 0 < p I → u*‖T I‖ + hs ((C.U I-T I)*centered U m) ≤ V)
    (x y : vec (Slot n)) (hs' : ‖x‖ * ‖y‖ ≤ s)
    (b : Bool) (v : Finset L → ℝ)
    (hv : ∀ I ∈ classOfSize L b, 0 < p I → |v I| ≤
      weightedVariation (native U) (C.cell I) x y (clipped u (level U))) :
    m * sumSq b p v ≤ 8 * s^2 *
      (u^2 * (m * total p b) + 2*V^2 * (Fintype.card L * total p (!b))) := by
  have a := sea_clip ha C.mass hu
  exact Catalog.joint (native U) x y C a (clip_pos hu (fine_height U)) b
    (fun I e => compare_row _ a C.mass C.mirror (T I) (h I e)) hs' hv

theorem Catalog.native_masks
    (T : (I : Finset L) → Matrix (↥I × Fin 2) (Slot n) ℂ)
    (hu : 0 ≤ u)
    (h : ∀ I, 0 < p I → u*‖T I‖ + hs ((C.U I-T I)*centered U m) ≤ V)
    (x y : vec (Slot n)) (hs' : ‖x‖ * ‖y‖ ≤ s)
    (b : Bool) (g : Finset L → Bands U → Bands U → ℂ) (z : Finset L → ℂ)
    (hg : ∀ I i j, ‖g I i j - z I‖ ≤
      max (clipped u (level U) i) (clipped u (level U) j)) :
    m * sumSq b p (fun I => ‖markedSum (native U) (C.cell I) x y (g I) -
      z I * ⟪x, act (C.cell I) y⟫_ℂ‖) ≤ 8 * s^2 *
      (u^2 * (m * total p b) + 2*V^2 * (Fintype.card L * total p (!b))) := by
  apply Catalog.native_joint ha C T hu h x y hs' b
  intro I _ _
  rw [abs_of_nonneg (norm_nonneg _)]
  simpa only [one_mul] using mask_error (native U) (C.cell I) x y
    (clipped u (level U)) (g I) (z I) 1 (by simpa only [one_mul] using hg I)

#print axioms PairObserver.Catalog.native_joint
#print axioms PairObserver.Catalog.native_masks

end PairObserver
end
