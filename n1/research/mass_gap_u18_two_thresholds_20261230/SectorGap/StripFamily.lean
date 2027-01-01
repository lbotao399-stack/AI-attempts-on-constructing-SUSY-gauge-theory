import SectorGap.StripCells

/-!
# The concrete family implication

The energy supplier for a retained coupling strictly above C is
reduced to readings at couplings at most C. No physical contact or
calibration is asked for at the first period. The analytic costs
and the first-period magnetic comparisons are still required.
-/

noncomputable section
open Filter Topology Set LatticeGap LatticeDag.Energy
namespace SectorGap.BareRunning.Schedule
open ZeroGrid Calibrated
variable {s : Schedule} (L : Listing s.drive) {n₀ M : ℝ}

def Tail (n₀ M : ℝ) : Prop :=
  ∀ (K : ℝ) (p : ℕ → ℕ), StrictMono p → 0 < p 0 →
    ∀ (x D r : ℕ → ℝ) (c : ℕ → ℕ → ℕ),
    (∀ h, x h ∈ Ioo s.family.lo s.family.hi ∧ x h ≤ s.cost ∧ StrictMono (c h) ∧
      Reads L (p h) (x h) (c h) (D h) (r h) ∧
      Real.exp (-(FromMoments.vol s.family (p h) * K)) ≤ D h) →
    ∃ k b, ∀ ε > 0, ∃ h a m,
      CellAt s.family n₀ M k b (p h) (D h) a m ∧
      TraceAt s.family (x h) (p h) (c h) (r h) a m ε

theorem tail_iff : Tail L n₀ M ↔ LinkedOn L n₀ M (Iic s.cost) := by
  constructor
  · intro u K p hp x D r c h
    have inc : StrictMono Nat.succ := fun _ _ l => Nat.succ_lt_succ l
    have m : 0 < (p ∘ Nat.succ) 0 := zero_lt_one.trans_le (hp.id_le 1)
    obtain ⟨k,b,t⟩ := u K (p ∘ Nat.succ) (hp.comp inc) m (x ∘ Nat.succ) (D ∘ Nat.succ)
      (r ∘ Nat.succ) (c ∘ Nat.succ) (fun j => h (j+1))
    refine ⟨k,b,fun ε he => ?_⟩
    obtain ⟨j,a,v,q⟩ := t ε he
    exact ⟨j+1,a,v,q⟩
  · exact fun u K p hp _ => u K p hp

def Measurements (s : Schedule) : Prop :=
  ∃ L : Listing s.drive, L.Count ∧ L.Relative ∧ L.Small 1 ∧ StripTwist L ∧
    ∃ n₀ > 0, ∃ M : ℝ, StripCells L n₀ M ∧ Tail L n₀ M

theorem extend_bounds (c : L.Count) (r : L.Relative) (l : L.Small 1)
    (tw : TwistBound L.scalar.disk)
    (g : Bands.Growth (Reached L) s.cost) (t : Bands.Sign (Reached L) s.cost)
    (f : FluxNonneg) :
    ZeroGrid.Inputs s.drive 1 1 s.cost := by
  obtain ⟨B,o⟩ := descend L c r
  obtain ⟨n,cover⟩ := Bands.cover s.cost s.family.hi increment
  have a := g.more o n
  have b := t.more o n
  have growth : EnergyGrowth L.scalar.disk := by
    intro η he
    obtain ⟨C,hC⟩ := a η he
    exact ⟨C,fun i x hx u hu H q e up =>
      hC i x H e ⟨hx,u,hu,q,up⟩ (Or.inr (hx.2.le.trans cover))⟩
  have sign : EnergyNonneg L.scalar.disk := by
    intro K ε he
    filter_upwards [b K ε he] with i q
    exact fun x hx u hu H z e up => q x H e ⟨hx,u,hu,z,up⟩ (hx.2.le.trans cover)
  exact ⟨L,⟨c,r,l,s.rate,s.shift⟩,
    L.checks_iff.mpr ((EnergyGrid.tests_iff (cap L r) (L.rate_iff.mp s.rate) f).mpr
      ⟨tw,growth,sign⟩)⟩

theorem Measurements.estimates (h : s.Measurements) (f : FluxNonneg) :
    ZeroGrid.Inputs s.drive 1 1 s.cost := by
  obtain ⟨L,c,r,l,w,n₀,hn,M,g,t⟩ := h
  have tw := (strip_iff L c r).mp w
  exact extend_bounds L c r l tw (short_growth L r l tw hn g)
    (short_sign L hn ((tail_iff L).mp t)) f

end SectorGap.BareRunning.Schedule

#print axioms SectorGap.BareRunning.Schedule.tail_iff
#print axioms SectorGap.BareRunning.Schedule.extend_bounds
#print axioms SectorGap.BareRunning.Schedule.Measurements.estimates
