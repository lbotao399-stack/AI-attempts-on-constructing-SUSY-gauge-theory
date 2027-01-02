import AxialCopies.Motion
import PatchGap.Native

/-! Construct the moving selected window at the original background. The affine extension is tested only on selected parents, and its central array must be the generated array. -/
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

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
variable {z : Site m}

open PhysicalWindows (Coordinate)
open PatchGap (Label Plaquette Predictor Data oriented loop word linear coord)
variable {H S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

open PhysicalWindows (activeSet liveLinks near walk)
open PatchGap (Bond price flipCost curlCost)
open Sprint19
variable {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {tree : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B : ℕ} {t δ r A D : ℝ} {h : H}
    {e : Link (l*m)} {c : Fin 3}

variable {k : ℝ} {s : Finset (Bond S T I)}
    (q : Admitted a d V seeds h F C R B s t δ r k)

open Filter Topology
open scoped Matrix.Norms.Operator
open PhysicalWindows (parents keep held frozen windows radius)
open PatchGap (potential rows)
variable [Fintype H] {X E : Type} [Fintype X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Link m → E →L[ℝ] (Fin 3 → ℝ)}
    {pick : X ↪ Link (l*m)} {N : ℕ}
    {ρ M P W T₀ D₀ T₁ D₁ y g b z : ℝ} {β : ℂ}
    {Z : E → Data H (l*m) m} {offset : E → Coordinate (l*m) → ℝ}

def native (q : Admitted a d V seeds h F C R B s t δ r k) (p : Paths l m tree)
    (sub : ∀ j, pick j ∈ liveLinks l m (center l) seeds tree r) (hρ : 0 < ρ)
    {J₀ : parents (liveLinks l m (center l) seeds tree r) (potential a.read) → Coordinate (l*m) → ℝ}
    (hp : WindowJets.Prices (PhysicalWindows.distance l m (center l)) ρ
      (a.atRow ∘ Subtype.val) J₀ M P)
    (raw : WindowJets.RowsAt N (0:E) t D₀ (fun w =>
      keep (liveLinks l m (center l) seeds tree r) (potential a.read) (rows (Z w))) J₀ T₀)
    (same : Z 0 = entries a d V) (hd : 0 ≤ D₁) (hc : 0 ≤ T₁)
    (v : ∀ j ∈ activeSet (frozen l m (center l) seeds tree r),
      WickJets.priced N (0:E) D₁ (t*T₁) (fun w => offset w j))
    (wide : radius l ρ (floor l R F C d h) (1+P*M) ≤ r)
    (hy : 0 < y) (hz : 0 < β.re) (hs : y/β.re ≤ z)
    (scale : t ≤ g*b) (nn : 0 ≤ W) (le : ∀ i, ‖L i‖ ≤ W) :
    WindowJets.Native N (0:E) (windows pick _ sub r (positive_range q))
      (fun w => keep (liveLinks l m (center l) seeds tree r) (potential a.read)
        (held (frozen l m (center l) seeds tree r) (offset w) (rows (Z w))))
      (fun w j => copied l (center l) (HeldChart.left L V t w) (pick j))
      t y g b (PhysicalWindows.width l ρ (floor l R F C d h) (1+P*M) z) β := by
  classical
  let mv := motion (l := l) L V N q.pos.le raw.lt nn le
  have hn : 1 < l*m := by have := q.controls.period_fine; omega
  refine PatchGap.native (U := copied l (center l) V) (B := 2*R) (Kf := F) (Kc := C)
    (Kt := 8*l+1) (R := 8*(2*R)+1) (A := inversePrice d h) (D := slopeCap B F C k s)
    sub (positive_range q) hn hρ hp raw ?_ hd hc v ?_ (q.small.trans (min_le_right _ _))
    wide hy hz hs q.pos scale mv.choose_spec.1 (fun j => (continuous L V _).continuousAt) ?_
  · rw [same]
    exact supported _ _ _
  · rw [same]
    exact tiles q.controls p rfl
  filter_upwards [mv.choose_spec.2] with w h
  exact fun j => h (pick j)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.native
