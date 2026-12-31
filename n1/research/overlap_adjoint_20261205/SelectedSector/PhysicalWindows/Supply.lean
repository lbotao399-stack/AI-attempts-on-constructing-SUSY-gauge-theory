import PhysicalWindows.Delay
import PhysicalWindows.Windows

/-! Construct WindowJets.Native from the original local affine coefficients and copied links. No spectral, shell or per-window comparison bound occurs among the inputs. -/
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
    {V : E → Rows (Coordinate (l*m)) F} {J : F → Coordinate (l*m) → ℝ}
    {a : F → Coordinate (l*m)} {links : E → X → SU2}
    {B Kf Kc Kt R : ℕ} {g t H N D T A L C b : ℝ} {β : ℂ}
    {pick : X ↪ Link (l*m)} {live : Finset (Link (l*m))}

def supply (sub : ∀ i, pick i ∈ live) (hr : 0 ≤ r)
    (hn : 1 < l*m) (hρ : 0 < ρ)
    (hp : Prices (distance l m o) ρ a J H N) (rows : RowsAt K u t L V J T)
    (patch : ∀ x ∈ activeSet live, Patch (windows pick live sub r hr) (V u) a B Kf Kc Kt R A D t x)
    (ht : t ≤ delay B Kf Kc Kt R D)
    (h : radius l ρ (lower B Kf Kc Kt R A) (1+N*H) ≤ r)
    (hy : 0 < y) (hz : 0 < β.re) (hs : y/β.re ≤ s)
    (small : 0 < t) (scale : t ≤ g*b) (nn : 0 ≤ C)
    (continuous : ∀ j, ContinuousAt (fun w => links w j) u)
    (move : ∀ᶠ w in 𝓝 u, ∀ j, speed K w t C (fun x => fundamental (links x j))) :
    Native K u (windows pick live sub r hr) V links t y g b
      (width l ρ (lower B Kf Kc Kt R A) (1+N*H) s) β := by
  let μ := lower B Kf Kc Kt R A
  let M := 1+N*H
  have hm : 0 < μ ∧ μ < 1 := lower_range
  have lu : 1 ≤ M := le_add_of_nonneg_right (mul_nonneg hp.hc hp.hr)
  have high := hm.2.trans_le lu
  have mp := zero_le_one.trans lu
  have spec : Spectral (distance l m o) ρ μ M M :=
    ⟨geometry l m o,hρ,hm.1,high,mp⟩
  exact ⟨roster l m r hr,distance l m o,a,J,ρ,decay ρ μ M M,r/25,μ,H,N,T,
    series l ρ μ M,L,C,fun _ => rfl,spec.geometry,hρ,hm.1,high,hp,rows,
    full_lower hn (selected_colors live) patch (absorb small.le ht),
    locality l m o hρ hm.1 high mp (threshold_le h),
    margin spec h,width_control spec hy hz hs h,hy,small,scale,nn,continuous,move⟩

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.supply
