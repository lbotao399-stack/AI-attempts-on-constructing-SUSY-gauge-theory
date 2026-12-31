import TrialShift.Disk

/-! Every fixed period sees exactly the old tail. Arbitrary increasing cutoff sequences are allowed. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift.Sparse

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

theorem twist (h : TwistBound S) (K : ℕ) : TwistBound (disk S K) := by
  intro i x hx ε he
  filter_upwards [h i x hx ε he, eventually_same (F := F) K i x] with N r e
  rw [za,zp]
  simp only [disk,e]
  exact r

theorem point {d : ℕ} (h : PointFloor S d) (K : ℕ) : PointFloor (disk S K) d := by
  obtain ⟨A,u⟩ := h
  refine ⟨A,fun i => ?_⟩
  filter_upwards [u i, eventually_gt_atTop (i*d+K)] with N r q
  obtain ⟨y,hy,k⟩ := r
  exact ⟨y,hy,by simpa only [disk,Disk.L,comp_apply,chart,if_neg q.ne'] using k⟩

theorem e_row (F : CouplingFamily) (K i N : ℕ) (x : ℝ) :
    energy ((family F K).tr x) i N = energy (F.tr (reparam F K i N x)) i N := by
  unfold energy
  rw [F.side_common (reparam F K i N x) x]
  rfl

theorem transfer {x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ} (hc : StrictMono c)
    (lim : LimitsAt (disk S K) x i c H r e) : LimitsAt S x i c H r e := by
  have p := hc.tendsto_atTop.eventually (eventually_same (F := F) K i x)
  refine ⟨lim.pos, lim.vacuum.congr' ?_, lim.ratio.congr' ?_, lim.energy.congr' ?_⟩
  · filter_upwards [p] with N a
    rw [za]
    simp only [disk, a]
  · filter_upwards [p] with N a
    change ratio ((F.tr (reparam F K i (c N) x)).size i (c N))
      ((F.tr (reparam F K i (c N) x)).β i (c N)) = _
    rw [a]
  · filter_upwards [p] with N a
    rw [e_row,a]

theorem keep_sign (h : EnergyNonneg S) (K : ℕ) : EnergyNonneg (disk S K) := by
  intro B ε e
  filter_upwards [h B ε e] with i r
  exact fun x hx c hc _ _ _ a => r x hx c hc _ _ _ (transfer hc a)

end TrialShift.Sparse

#print axioms TrialShift.Sparse.twist
#print axioms TrialShift.Sparse.point
#print axioms TrialShift.Sparse.e_row
#print axioms TrialShift.Sparse.transfer
#print axioms TrialShift.Sparse.keep_sign
