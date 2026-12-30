import WilsonPatch.FreeLimit
import WilsonPatch.OrderedWindow

/-!
# The two actual columns have the same leading cost on the original boxes
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



def residualLog (p : PatchChoice) (b : Micro S) :=
  (log (b.quotient (3^p.j)) - log (b.mass^2 * (3*(b.side:ℝ)^4)^2)) /
    ((b.side:ℝ)^4 * log b.side)

theorem residual_identity (m : 0 < M) (a : fineTime p M b.side)
    (q : b.β ≤ B*(b.side:ℝ)^2) :
    normalizedCost b.vac - normalizedCost (b.pair (3^p.j)) = residualLog p b := by
  have v := vacuum_budget m a q
  have t := pair_budget m a q
  rw [normalizedCost,normalizedCost,←sub_div,residualLog,Micro.quotient,
    Real.log_div t.positive.ne' v.positive.ne',freeCost,freeCost,
    show b.vac.scale = 1 from rfl,Real.log_one,
    show (b.pair (3^p.j)).scale = b.mass^2 * (3*(b.side:ℝ)^4)^2 from rfl]
  ring

theorem fine_on_boxes (p : PatchChoice) :
    ∃ M : ℕ, 0 < M ∧ ∃ J : ℕ, ∀ {S : MagneticScales} (Y : Boxes S)
      (l j : ℕ), J ≤ j → fineTime p M (Y.fixed l j).side := by
  obtain ⟨M,m,L,g⟩ := onset p 2
  refine ⟨M,m,L,?_⟩
  intro S Y l j d
  have y : L ≤ periodIndex S.x Y.i + Y.k * Y.N j :=
    (d.trans (Y.deeper.id_le j)).trans
      ((Nat.le_mul_of_pos_left _ Y.kpos).trans (Nat.le_add_left _ _))
  have u : (Y.fixed l j).side = 32*3^Y.i*3^(periodIndex S.x Y.i + Y.k * Y.N j) := by
    change S.n*(3^Y.k)^(Y.N j) = _
    rw [Y.side,←pow_mul,mul_assoc,←pow_add]
  rw [u]
  exact (g Y.i _ y).1

variable {ι : Type*} {w : Filter ι}

theorem sector_limits (Y : Boxes S) (p : PatchChoice) (l j : ι → ℕ)
    (r : Tendsto j w atTop)
    (q : ∀ᶠ i in w, (Y.fixed (l i) (j i)).β ≤ B*((Y.fixed (l i) (j i)).side:ℝ)^2)
    (slope : Tendsto (fun i => let a := Y.fixed (l i) (j i); log (1+a.β) / log a.side) w (𝓝 2)) :
    Tendsto (fun i => normalizedCost (Y.fixed (l i) (j i)).vac) w (𝓝 9) ∧
    Tendsto (fun i => normalizedCost ((Y.fixed (l i) (j i)).pair (3^p.j))) w (𝓝 9) ∧
    Tendsto (fun i => residualLog p (Y.fixed (l i) (j i))) w (𝓝 0) := by
  obtain ⟨M,m,J,f⟩ := fine_on_boxes p
  let a := fun i => Y.fixed (l i) (j i)
  have t := sides_grow Y l j r
  have g : ∀ᶠ i in w, fineTime p M (a i).side := by
    filter_upwards [r.eventually (eventually_ge_atTop J)] with i e
    exact f Y _ _ e
  have h := free_limit (K:=commonCost p M B) (B:=B) (l:=w) (fun _ => S) a
    (fun i => (a i).vac) t
    ((g.and q).mono fun _ x => ⟨vacuum_budget m x.1 x.2,x.2⟩) slope
  have u := free_limit (K:=commonCost p M B) (B:=B) (l:=w) (fun _ => S) a
    (fun i => (a i).pair (3^p.j)) t
    ((g.and q).mono fun _ x => ⟨pair_budget m x.1 x.2,x.2⟩) slope
  refine ⟨h,u,?_⟩
  have d := h.sub u
  rw [sub_self] at d
  apply d.congr'
  filter_upwards [g,q] with i e c
  exact residual_identity m e c

#print axioms XuGap.MagneticGrid.WilsonPatch.residualLog
#print axioms XuGap.MagneticGrid.WilsonPatch.residual_identity
#print axioms XuGap.MagneticGrid.WilsonPatch.fine_on_boxes
#print axioms XuGap.MagneticGrid.WilsonPatch.sector_limits

end XuGap.MagneticGrid.WilsonPatch
