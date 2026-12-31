import TrialShift.Inputs

/-! A change at one cutoff per period inside the original trajectory and family types. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift.Sparse

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

def reparam (F : CouplingFamily) (K i N : ℕ) (x : ℝ) : ℝ :=
  if N = i+K then F.lo + (x-F.lo)/4 else x

theorem inside (K i N : ℕ) {x : ℝ} (hx : x ∈ F.I) : reparam F K i N x ∈ F.I := by
  unfold reparam
  split
  · constructor <;> linarith [show F.lo ≤ x from hx.1, show x ≤ F.hi from hx.2]
  · exact hx

theorem eventually_same (K i : ℕ) (x : ℝ) :
    ∀ᶠ N in atTop, reparam F K i N x = x := by
  filter_upwards [eventually_gt_atTop (i+K)] with N hN
  exact if_neg hN.ne'

def row (F : CouplingFamily) (K : ℕ) (x : ℝ) : Trajectory :=
  { F.tr x with
    lattice := fun i N => (F.tr (reparam F K i N x)).lattice i N
    lattice_side := by
      intro i N
      have h := (F.tr (reparam F K i N x)).lattice_side i N
      rwa [F.a_common _ x,F.side_common _ x] at h
    β := fun i N => (F.tr (reparam F K i N x)).β i N
    β_nonneg := fun i N => (F.tr _).β_nonneg i N
    β_run := by
      intro i
      apply ((F.tr x).β_run i).congr'
      filter_upwards [eventually_same (F := F) K i x] with N h using by simp only [h]
    m_lim := by
      intro i t
      apply ((F.tr x).m_lim i t).congr'
      filter_upwards [eventually_same (F := F) K i x] with N h using by simp only [h] }

def family (F : CouplingFamily) (K : ℕ) : CouplingFamily :=
  { F with
    tr := row F K
    a_common := F.a_common
    side_common := F.side_common
    rate := by
      obtain ⟨a,ha,b,r⟩ := F.rate
      refine ⟨a/4,by positivity,max 0 b,?_⟩
      intro i N x hx y hy h
      have s := inside K i N (F := F) hx
      have t := inside K i N (F := F) hy
      have m : (y-x)/4 ≤ reparam F K i N y - reparam F K i N x ∧
          reparam F K i N y - reparam F K i N x ≤ y-x := by
        unfold reparam
        split <;> constructor <;> linarith
      have u := sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr h) (by norm_num : (0:ℝ) ≤ 4)).trans m.1)
      have v := r i N _ s _ t u
      constructor
      · rw [show a/4*(y-x) = a*((y-x)/4) by ring]
        exact (mul_le_mul_of_nonneg_left m.1 ha.le).trans v.1
      · exact v.2.trans (mul_le_mul (le_max_right _ _) m.2 (sub_nonneg.mpr u) (le_max_left _ _)) }

theorem lattice (h : Lattices F j l) (K : ℕ) : Lattices (family F K) j l :=
  ⟨h.pos,h.spacing,h.side⟩

end TrialShift.Sparse

#print axioms TrialShift.Sparse.inside
#print axioms TrialShift.Sparse.eventually_same
#print axioms TrialShift.Sparse.lattice
