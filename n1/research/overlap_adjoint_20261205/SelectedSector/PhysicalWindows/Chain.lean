import PhysicalWindows.Supply
import PhysicalWindows.Restriction
import PhysicalWindows.HeldRows
import PhysicalWindows.Clear

/-! Original selection, frozen evaluation and Gram reconstruction at a single chart. The unrestricted roster needs no price or derivative estimate on unselected parents. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open WindowJets ActualPhysicalWindowResidual851
open OccupiedCover ActualNativeFaceSelectorBall851 Sprint19
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {ρ μ M r y s : ℝ}

open HeldChart Filter Topology ActualFiniteSU2OverlapU01
open scoped Matrix.Norms.Operator
variable {X E F : Type} [Fintype X] [DecidableEq X] [Fintype F] [DecidableEq F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ} {u : E}
    {V : E → Rows (Coordinate (l*m)) F}
    {a : F → Coordinate (l*m)} {links : E → X → SU2}
    {B Kf Kc Kt R : ℕ} {g t H N D T A L C b : ℝ} {β : ℂ}
    {pick : X ↪ Link (l*m)} {tree : Finset (Link (l*m))}
    {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {read : F → Finset (Link (l*m))} {L₁ T₁ : ℝ}
    {q : E → Coordinate (l*m) → ℝ}
open WickJets

def chain (sub : ∀ i, pick i ∈ liveLinks l m o seeds tree r) (hr : 0 ≤ r)
    (hn : 1 < l*m) (hρ : 0 < ρ)
    {J : parents (liveLinks l m o seeds tree r) read → Coordinate (l*m) → ℝ}
    (hp : Prices (distance l m o) ρ (a ∘ Subtype.val) J H N)
    (raw : RowsAt K u t L (fun w => keep (liveLinks l m o seeds tree r) read (V w)) J T)
    (support : possible (V u) read)
    (hl : 0 ≤ L₁) (hc : 0 ≤ T₁)
    (v : ∀ z ∈ activeSet (frozen l m o seeds tree r), priced K u L₁ (t*T₁) (fun w => q w z))
    (patch : ∀ x ∈ activeSet (liveLinks l m o seeds tree r),
      Patch (windows pick _ sub r hr) (V u) a B Kf Kc Kt R A D t x)
    (ht : t ≤ delay B Kf Kc Kt R D)
    (h : radius l ρ (lower B Kf Kc Kt R A) (1+N*H) ≤ r)
    (hy : 0 < y) (hz : 0 < β.re) (hs : y/β.re ≤ s)
    (small : 0 < t) (scale : t ≤ g*b) (nn : 0 ≤ C)
    (continuous : ∀ j, ContinuousAt (fun w => links w j) u)
    (move : ∀ᶠ w in 𝓝 u, ∀ j, speed K w t C (fun x => fundamental (links x j))) :
    Native K u (windows pick _ sub r hr)
      (fun w => keep (liveLinks l m o seeds tree r) read
        (held (frozen l m o seeds tree r) (q w) (V w)))
      links t y g b (width l ρ (lower B Kf Kc Kt R A) (1+N*H) s) β :=
  supply sub hr hn hρ hp (held_rows raw hp (geometry l m o) hρ.le hl hc v)
    (fun x hx => (patch x hx).restrict rfl support)
    ht h hy hz hs small scale nn continuous move

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.chain
