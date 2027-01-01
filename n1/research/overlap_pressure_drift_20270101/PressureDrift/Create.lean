import PressureDrift.Budget

/-! One guard per cutoff, on the entire physical interval. Its coefficient and integrated budget are uniform. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

def Holds (S : Disk F) (d : ℕ) (k M B : ℝ) (i N : ℕ) (G : ℝ → ℝ) : Prop :=
  Budget F.lo F.hi k M G ∧
  Nonempty (Lifts F.lo F.hi (rise S.R) B G (velocityAt S d i N)) ∧
  ∀ x ∈ F.I, Real.exp (-(vol S d i * G x)) ≤ ‖S.F (i*d) N x‖ ∧
    Real.exp (-(vol S d i * G x)) ≤ ‖S.FP (i*d) N x‖

theorem create (size : PartitionSize S) {hc : 0 < C} {width : F.lo+4*C ≤ F.hi}
    (e : Anchored S d C hc width) {k : ℝ} (hk : 0 < k) :
    ∃ M > 0, ∃ B : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∃ G, Holds S d k M B i N G := by
  obtain ⟨U,s⟩ := size
  obtain ⟨A,ap,o⟩ := e
  let b := |U| + A
  let M := 2*allowance F.lo F.hi (S.R/2) b k
  refine ⟨max M 1,by positivity,2*heightCap (rise S.R) (S.R/2) b,?_⟩
  filter_upwards [o] with i hi
  filter_upwards [hi] with N h
  obtain ⟨x,hx,hp,ha⟩ := h
  have X : x ∈ F.I := ⟨hx.1,hx.2.trans width⟩
  have v : 0 < vol S d i := pow_pos (Energy.side_pos F.lo _) _
  obtain ⟨a,p,t⟩ := s (i*d) N
  have u : Real.exp (U*S.L (i*d)^4) ≤ Real.exp (|U| * vol S d i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) v.le)
  obtain ⟨z⟩ := from_bounds S.lo S.hi S.pos v ap (abs_nonneg U) a
    (fun y hy => (t y hy).1.trans u) X ha (fun y hy => norm_pos_iff.mp (norm_pos_A (S := S) hy _ _))
  obtain ⟨w⟩ := from_bounds S.lo S.hi S.pos v ap (abs_nonneg U) p
    (fun y hy => (t y hy).2.trans u) X hp (fun y hy => norm_pos_iff.mp (norm_pos_P (S := S) hy _ _))
  obtain ⟨G,b,l,c⟩ := guard_pair (abs_nonneg U) z w hk
  exact ⟨G,⟨b.pos,b.cont,fun a d ha h hd ξ g =>
    (b.bound a d ha h hd ξ g).trans (le_max_left ..)⟩,l,c⟩

end PressureDrift

#print axioms PressureDrift.create
