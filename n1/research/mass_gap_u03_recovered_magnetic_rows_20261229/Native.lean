import Recovered.Maximum
import PatchChoice

/-! Register the original unaveraged matrix via the reflected physical orientation, at native weight one. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 450000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryReflectedPair948 XuGap.ActualStationaryReflectedPairReality948
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedPositive948
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualMagneticGraphProjector XuGap.ActualMagneticGraphClosure
variable {K : Op n} {M : Type} {E : Chart n M} {V : Data E A} {B W : ℝ}
open XuGap.ActualNativePhysicalSignDefect (nativeRate_nonneg)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativeTorusWeight (torusWeight)

def asStationary (h : jReal pairPhysical K) (hw : 0 ≤ W)
    (g : edges K (W*(n:ℝ)⁻¹^2)) : Stationary (pushMatrix K) W := by
  have v := edges_map g (nativeSlot n).symm (push_norm K)
  refine ⟨0,le_rfl,nativeRate_nonneg,hw,reflected_real K h,?_,?_⟩
  · intro i
    simpa only [stationaryWeight,torusWeight,zero_mul,Real.exp_zero,one_mul] using v.1 i
  intro j
  simpa only [stationaryWeight,torusWeight,zero_mul,Real.exp_zero,one_mul] using v.2 j

def uniformPrice (s : Selection) (B : ℝ) := common B * markPrice s

def exactStationary (h : V.realTerms) (b : capped V B)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (f : 2*markPrice s ≤ n) : Stationary (pushMatrix V.raw) (uniformPrice s B) :=
  asStationary (reality h)
    (mul_nonneg (common_nonneg ((cap_nonneg V.H).trans b.1)) (mark_pos s).le)
    (actual_common b q f)

def positive (k : ℕ) (A : Config n) :=
  positiveProjection (physicalRaw k (seam A)) (physicalRaw_hermitian k (seam A))

def physicalGraph (k : ℕ) (A : Config n) (K : Op n) :=
  graphF (positive k A) (graphC (positive k A) K)

theorem graph_sampled (k : ℕ) (A : Config n) (K : Op n) :
    terminalGraph k A (pushMatrix K) =
      graphF (sampledH k (seam A)) (sampledC k A (pushMatrix K)) :=
  XuGap.MagneticGrid.pull_graph (occupiedNative k (seam A))
    (graphC (occupiedNative k (seam A)) (pushMatrix K))

theorem graph_join {K : Op n} (k : ℕ)
    (r : sampledH k (seam A) = positive k A)
    (u : sampledC k A (pushMatrix K) = graphC (positive k A) K) :
    terminalGraph k A (pushMatrix K) = physicalGraph k A K :=
  Eq.trans (graph_sampled k A K) (congrArg₂ graphF r u)

theorem terminal_positive {δ : ℝ} (k : ℕ) (h : loops (seam A) δ) (hd : 0 ≤ δ)
    (v : loss δ < 1) : sampledH k (seam A) = positive k A :=
  (physical_positive_eq_sampled k (seam A) δ hd h v).symm

theorem terminal_push {δ : ℝ} (k : ℕ) (h : loops (seam A) δ) (hd : 0 ≤ δ)
    (v : loss δ < 1) : sampledC k A (pushMatrix K) = graphC (positive k A) K :=
  by
    rw [sampledC,XuGap.ActualStationaryReflectedGraphRegistration948.pull_graph,pull_push]
    exact congrArg (fun H => graphC H K) (terminal_positive k h hd v)

theorem terminal_equal {D : ℝ} (k : ℕ) (hD : 0 ≤ D)
    (h : loops (seam A) (D*(n:ℝ)⁻¹^2)) (t : nativeTime D W n) :
    sampledH k (seam A) = positive k A ∧
    sampledC k A (pushMatrix K) = graphC (positive k A) K ∧
    terminalGraph k A (pushMatrix K) = physicalGraph k A K := by
  have d : 0 ≤ D*(n:ℝ)⁻¹^2 := by positivity
  have v := lt_of_le_of_lt (loss_ready t) (by norm_num : (1:ℝ)/2 < 1)
  exact ⟨terminal_positive k h d v,terminal_push k h d v,
    graph_join k (terminal_positive k h d v) (terminal_push k h d v)⟩

#print axioms XuGap.MagneticGrid.Recovered.asStationary
#print axioms XuGap.MagneticGrid.Recovered.uniformPrice
#print axioms XuGap.MagneticGrid.Recovered.exactStationary
#print axioms XuGap.MagneticGrid.Recovered.positive
#print axioms XuGap.MagneticGrid.Recovered.physicalGraph
#print axioms XuGap.MagneticGrid.Recovered.graph_sampled
#print axioms XuGap.MagneticGrid.Recovered.graph_join
#print axioms XuGap.MagneticGrid.Recovered.terminal_positive
#print axioms XuGap.MagneticGrid.Recovered.terminal_push
#print axioms XuGap.MagneticGrid.Recovered.terminal_equal

end XuGap.MagneticGrid.Recovered
end
