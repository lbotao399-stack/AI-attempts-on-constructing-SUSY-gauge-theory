import FrozenLog.Physical
import AxialCopies.Native

/-! On arbitrary frozen group inputs, supply the offset function and every derivative price of the held terms to the genuine compressed window. -/
namespace XuGap.FrozenLog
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
open AxialCopies (Geometry Terms Admitted)
open PatchGap (Label Plaquette Predictor Data oriented loop word linear coord)
variable {H S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

open PhysicalWindows (activeSet liveLinks near walk)
open PatchGap (Bond price flipCost curlCost)
open Sprint19
variable {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {tree : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B : ℕ} {t δ r A D : ℝ} {h : H}
    {e : Link (l*m)} {c : ℝ}

variable {k : ℝ} {s : Finset (Bond S T I)}
    (q : Admitted a d V seeds h F C R B s t δ r k)

open Filter Topology
open scoped Matrix.Norms.Operator
open PhysicalWindows (parents keep held windows)
open AxialCopies (Paths center entries copied positive_range floor)
open PatchGap (potential rows)
variable [Fintype H] {X E : Type} [Fintype X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Link m → E →L[ℝ] (Fin 3 → ℝ)}
    {pick : X ↪ Link (l*m)} {N : ℕ}
    {ρ M P W T₀ D₀ y g b z : ℝ} {β : ℂ}
    {Z : E → Data H (l*m) m}

def native (χ : Profile) (U : Config (l*m)) (hc : 0 < c)
    (q : Admitted a d V seeds h F C R B s t δ r k) (p : Paths l m tree)
    (sub : ∀ j, pick j ∈ liveLinks l m (center l) seeds tree r) (hρ : 0 < ρ)
    {J₀ : parents (liveLinks l m (center l) seeds tree r) (potential a.read) → Coordinate (l*m) → ℝ}
    (hp : WindowJets.Prices (PhysicalWindows.distance l m (center l)) ρ
      (a.atRow ∘ Subtype.val) J₀ M P)
    (raw : WindowJets.RowsAt N (0:E) t D₀ (fun w =>
      keep (liveLinks l m (center l) seeds tree r) (potential a.read) (rows (Z w))) J₀ T₀)
    (same : Z 0 = entries a d V)
    (wide : PhysicalWindows.radius l ρ (floor l R F C d h) (1+P*M) ≤ r)
    (hy : 0 < y) (hz : 0 < β.re) (hs : y/β.re ≤ z)
    (scale : t ≤ g*b) (nn : 0 ≤ W) (le : ∀ i, ‖L i‖ ≤ W) :
    WindowJets.Native N (0:E) (windows pick _ sub r (positive_range q))
      (fun w => keep (liveLinks l m (center l) seeds tree r) (potential a.read)
        (held (PhysicalWindows.frozen l m (center l) seeds tree r) (offset χ U V L c t w) (rows (Z w))))
      (fun w j => copied l (center l) (HeldChart.left L V t w) (pick j))
      t y g b (PhysicalWindows.width l ρ (floor l R F C d h) (1+P*M) z) β :=
  AxialCopies.native q p sub hρ hp raw same
    (mul_nonneg (slope_nn N) (rate_nn N nn)) (cost_nn χ N hc)
    (fun j _ => (prices χ U V L N hc q.pos raw.lt nn le).self_of_nhds j)
    wide hy hz hs scale nn le

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.native
