import PhysicalComparison.Noise

/-! Both components of the physical row inequality follow from the literal comparison at the registered output plaquette. No injectivity of the registration is required. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851 NativeSchwartz
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeCurvatureChord851 (chord)
open AxialSupply (Box site lift curvature)
open Step17Source.Occupied.Marked (ActualOldRawPatchFace432)
open PatchGap (Plaquette)
open AxialCopies (cell center)
open ActualRepairCompatiblePair851 (fineCenter)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m]
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := SeedBudget.torus m
open ActualPhysicalRowPriceBinding851 (Input)
open SeedReserves (rf rn rc)
variable {F B C K : Type} [Fintype F] [Fintype B]
    (X : Input (n := l*m) (m := m) (F := F) (B := B) (C := C) (K := K))
    (f : F → ActualNativeFaceSelectorBall851.Site m)
    (g : C → ActualNativeFaceSelectorBall851.Site m)
    (b : B → ActualNativeFaceSelectorBall851.Site m)
    {U : Config (l*m)} {V Q : Config m}
    (labels : SeedEnergy.Roster X f g b U V Q)
variable (J : ℕ) (hl : 0 < l)
local notation "r" => ((J+3)*l)
local notation "width" => (2*r+1+2*l)
local notation "Faces" => ActualOldRawPatchFace432 (lift r (p:=2*r+1+2*l))
local notation "root" => fineCenter l hl (n:=l*m) rfl
variable {W : ℕ} {α : ℝ}
    (odd : l = 2*(l/2)+1) (wide : 2*((J+3)*l)+1+2*l ≤ W*(l*m))
    (ha : 0 ≤ α) (region : Finset C)

def localPrice (U : Config (l*m)) (V Q : Config m) (α : ℝ) (s : Plaquette m) :=
  chord (ActualU1GaugeAdmissionU01.plaquetteGroup V s.1 s.2.1.1 s.2.1.2) ≤
    FrameComparison.boundary (TreeSlice.noise V Q) s.1 s.2.1.1 s.2.1.2 +
    α * curvature r (root s.1) U width

include odd wide ha in
theorem chart (c : C) (hp : localPrice J hl U V Q α (labels.labels.output c)) :
    rc X c ≤ (∑ i, window (J+10) (α*(W:ℝ)^4) (g c) (f i) * rf X i) +
      (∑ j, window (J+10) 4 (g c) (b j) * rn X j) := by
  rw [rc,labels.labels.value,TreeSlice.curvature,← chord_read,add_comm]
  exact hp.trans (add_le_add (noise X f g b labels c J) (scaled X f g b labels J hl odd c wide ha))

theorem window_le {Y : Type} [PseudoMetricSpace Y] (h : 0 ≤ α) (D : ℕ) (x y : Y) :
    window D α x y ≤ α := by
  unfold window
  split
  · exact le_rfl
  exact h

theorem window_support {Y : Type} [PseudoMetricSpace Y] {D : ℕ} {x y : Y}
    (h : window D α x y ≠ 0) : dist x y ≤ (D:ℝ) := by
  by_contra e
  exact h (if_neg e)

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.localPrice
#print axioms XuGap.PhysicalComparison.chart
#print axioms XuGap.PhysicalComparison.window_le
#print axioms XuGap.PhysicalComparison.window_support
