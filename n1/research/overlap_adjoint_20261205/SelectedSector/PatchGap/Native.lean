import PatchGap.Tile

/-! Build the selected Gaussian input at the same chart. The central coefficients are the physical weighted rows, with the complete potential of their common parent. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open WindowJets ActualPhysicalWindowResidual851
open OccupiedCover ActualNativeFaceSelectorBall851 Sprint19
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {ρ r y s : ℝ}

open HeldChart Filter Topology ActualFiniteSU2OverlapU01 PhysicalWindows WickJets
open scoped Matrix.Norms.Operator
variable {X E G : Type} [Fintype X] [DecidableEq X] [Fintype G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ} {u : E}
    {V : E → Data G (l*m) m} {U : Config (l*m)}
    {a : Label G (l*m) m → Coordinate (l*m)} {links : E → X → SU2}
    {B Kf Kc Kt R : ℕ} {g t H N D T A L C b : ℝ} {β : ℂ}
    {pick : X ↪ Link (l*m)} {tree : Finset (Link (l*m))}
    {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {read : Reads G (l*m) m} {L₁ T₁ : ℝ}
    {q : E → Coordinate (l*m) → ℝ}

def native (sub : ∀ i, pick i ∈ liveLinks l m o seeds tree r) (hr : 0 ≤ r)
    (hn : 1 < l*m) (hρ : 0 < ρ)
    {J : parents (liveLinks l m o seeds tree r) (potential read) → Coordinate (l*m) → ℝ}
    (hp : Prices (distance l m o) ρ (a ∘ Subtype.val) J H N)
    (raw : RowsAt K u t L (fun w => keep (liveLinks l m o seeds tree r)
      (potential read) (rows (V w))) J T)
    (support : Supported read (V u))
    (hl : 0 ≤ L₁) (hc : 0 ≤ T₁)
    (v : ∀ z ∈ activeSet (frozen l m o seeds tree r), priced K u L₁ (t*T₁) (fun w => q w z))
    (tiles : ∀ x ∈ activeSet (liveLinks l m o seeds tree r),
      Tile (windows pick _ sub r hr) (V u) a U B Kf Kc Kt R A D t x)
    (ht : t ≤ delay B Kf Kc Kt R D)
    (h : radius l ρ (lower B Kf Kc Kt R A) (1+N*H) ≤ r)
    (hy : 0 < y) (hz : 0 < β.re) (hs : y/β.re ≤ s)
    (small : 0 < t) (scale : t ≤ g*b) (nn : 0 ≤ C)
    (continuous : ∀ j, ContinuousAt (fun w => links w j) u)
    (move : ∀ᶠ w in 𝓝 u, ∀ j, speed K w t C (fun x => fundamental (links x j))) :
    Native K u (windows pick _ sub r hr)
      (fun w => keep (liveLinks l m o seeds tree r) (potential read)
        (held (frozen l m o seeds tree r) (q w) (rows (V w))))
      links t y g b (width l ρ (lower B Kf Kc Kt R A) (1+N*H) s) β := by
  classical
  exact PhysicalWindows.chain (V := fun w => rows (V w)) sub hr hn hρ hp raw
    (PatchGap.support read support) hl hc v (fun x hx => (tiles x hx).patch)
    ht h hy hz hs small scale nn continuous move

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.native
