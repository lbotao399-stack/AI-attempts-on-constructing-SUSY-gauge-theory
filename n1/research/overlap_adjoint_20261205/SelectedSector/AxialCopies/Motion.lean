import AxialCopies.Gap
import HeldChart.Array

/-! A simultaneous left variation on coarse links induces the identical linear variation on every crossing copy and zero on every internal link. Repeated copies incur no multiplicity in this bound. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (parent distance_le distance_self distance_symm distance_add distance_reverse)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {x y : Site (l*m)} {i j : Fin 4}

open Filter Topology
open scoped Matrix.Norms.Operator
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {t D : ℝ} (L : Link m → E →L[ℝ] (Fin 3 → ℝ)) (V : Config m)

def directions (l : ℕ) [NeZero l] (L : Link m → E →L[ℝ] (Fin 3 → ℝ))
    (e : Link (l*m)) : E →L[ℝ] (Fin 3 → ℝ) :=
  if crosses l m (center l) e.1 e.2 then L (bond l m e) else 0

theorem commute (w : E) :
    copied l (center l) (HeldChart.left L V t w) =
      HeldChart.left (directions l L) (copied l (center l) V) t w := by
  funext e
  by_cases h : crosses l m (center l) e.1 e.2 <;>
    simp [copied,HeldChart.left,directions,bond,h,HeldChart.link_zero]

theorem norm_directions (hd : 0 ≤ D) (h : ∀ i, ‖L i‖ ≤ D) (e : Link (l*m)) :
    ‖directions l L e‖ ≤ D := by
  rw [directions]
  split
  · exact h _
  rwa [norm_zero]

theorem continuous (e : Link (l*m)) :
    Continuous (fun w => copied l (center l) (HeldChart.left L V t w) e) := by
  simp_rw [commute]
  exact HeldChart.left_cont _ _ _

theorem motion (K : ℕ) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D) (h : ∀ i, ‖L i‖ ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in 𝓝 (0:E), ∀ e : Link (l*m),
      HeldChart.speed K w t B
        (fun v => fundamental (copied l (center l) (HeldChart.left L V t v) e)) := by
  obtain ⟨C,c,b⟩ := HeldChart.all_controls K
  refine ⟨HeldChart.rate K C D,HeldChart.nonnegative c hd,?_⟩
  simp_rw [commute]
  exact HeldChart.left_rate _ _ ht lt hd (norm_directions _ hd h) c b

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.directions
#print axioms XuGap.AxialCopies.commute
#print axioms XuGap.AxialCopies.norm_directions
#print axioms XuGap.AxialCopies.continuous
#print axioms XuGap.AxialCopies.motion
