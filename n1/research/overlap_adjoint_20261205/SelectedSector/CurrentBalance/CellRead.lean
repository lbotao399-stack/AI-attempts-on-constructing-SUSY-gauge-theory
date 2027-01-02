import SelectedSector.CellPairs
import SelectedSector.CellSupport
import SelectedSector.FluxWeights

/-! One finite set of seminorms bounds the fixed probe for every period and every coupling. No comparison between the two vacua is used here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

open LatticeGap.Xi
variable {j l q t : ℕ} {D : Notes (fam.tr x)} {M K b C : ℝ}

def testSize (q t : ℕ) (b : ℝ) : Prop :=
  ∀ m ≤ t, SchwartzMap.seminorm ℂ 0 m (cellFlux q).g ≤ b ∧
    ∀ ν, SchwartzMap.seminorm ℂ 0 m (partialT ν (cellFlux q).f) ≤ b

theorem cell_test_size (q t : ℕ) : ∃ b : ℝ, 0 < b ∧ testSize q t b := by
  let s (p : Fin (t+1) × Fin 4) := max
    (SchwartzMap.seminorm ℂ 0 p.1 (cellFlux q).g)
    (SchwartzMap.seminorm ℂ 0 p.1 (partialT p.2 (cellFlux q).f))
  obtain ⟨B,hB⟩ := (Set.finite_range s).bddAbove
  refine ⟨max 1 B,lt_of_lt_of_le one_pos (le_max_left _ _),fun m hm => ?_⟩
  have h (ν : Fin 4) := (hB (Set.mem_range_self (f:=s) (⟨m,Nat.lt_succ_of_le hm⟩,ν))).trans
    (le_max_right 1 B)
  exact ⟨(le_max_left _ _).trans (h 0),fun ν => (le_max_right _ _).trans (h ν)⟩

def SmallCell.supports (A : SmallCell S D i q c K) (U : Fin 4 → TimeCurrent D) (t : ℕ) : Prop :=
  A.order ≤ t ∧ A.margin ≤ smallSide q/16 ∧ ∀ ν α j, (U ν).label α j ∈ A.labels

theorem SmallCell.reading (A : SmallCell S D i q c K) (mesh : Lattices fam j l)
    (hc : StrictMono c) (lim : LimitsAt S x i c H r e) (hm : 0 ≤ M) (hb : 0 ≤ H+M)
    {U : Fin 4 → TimeCurrent D} (su : A.supports U t) (bound : currentWeights U C)
    (hp : 0 < b) (sz : testSize q t b) :
    ∀ᶠ n in atTop, |readFluxA U (cellFlux q) i (c n)| ≤
      4*C^2 * (b^2*((K+1)*cellFactor q H M)) := by
  obtain ⟨order,hd,label⟩ := su
  have entry : ∀ᶠ n in atTop, ∀ α ν j k,
      ‖wordVal D.R D.z i (c n) (fluxWord U (cellFlux q) ν α j k)‖ ≤
        b^2*((K+1)*cellFactor q H M) := by
    simp only [Filter.eventually_all]
    intro α ν j k
    refine A.pair mesh hc lim hm hb (A.orbit 0 _ (label ν α j)) (label 0 α k)
      (fun y hy => cell_inner_box hd (cell_annulus ν hy).1)
      ?_ (cell_apart hd ν _ _) hp (fun m h => (sz m (h.trans order)).2 ν)
      (fun m h => (sz m (h.trans order)).1)
    change tsupport (cellMassTest q) ⊆ _
    rw [support_mass]
    exact (Metric.closedBall_subset_closedBall (by linarith [smallSide_pos q])).trans (cell_inner_box hd)
  have hk := A.one
  have h := cellFactor_one hb q
  exact entry.mono fun n hn => flux_upper U bound _ _ (by positivity) hn

#print axioms XuGap.SelectedSector.testSize
#print axioms XuGap.SelectedSector.cell_test_size
#print axioms XuGap.SelectedSector.SmallCell.supports
#print axioms XuGap.SelectedSector.SmallCell.reading
end XuGap.SelectedSector
