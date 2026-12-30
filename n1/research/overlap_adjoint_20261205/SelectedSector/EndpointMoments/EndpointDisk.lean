import SelectedSector.IntervalPrices
import SelectedSector.DiskReduction

/-! Keep the exact fitted complex coupling and the single
holomorphic vacuum subtraction. The bound on its exponential
is per lattice and need not be uniform in either lattice index. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open Metric
variable {fam : CouplingFamily} (S : Disk fam) (W : ℕ → ℕ → ℂ → ℂ) (i N : ℕ)

def diskStep (z : ℂ) := ((fam.tr fam.hi).β i N:ℂ) - S.b i N z

def diskFactor (z : ℂ) :=
  Complex.exp (-W i N z) *
    Complex.exp (-diskStep S i N z * (6*((fam.tr fam.lo).size i N:ℂ)^4))

def diskMass (fam : CouplingFamily) (i N : ℕ) :=
  max (ZA fam fam.hi i N) (ZP fam fam.hi i N)

abbrev DiskList (i N : ℕ) :=
  MomentNodes (ball 0 S.R) (diskStep S i N) (diskFactor S W i N)
    ((fam.tr fam.lo).size i N) (diskMass fam i N)

theorem diskStep_bound (rate : CouplingRate S) :
    ∃ T : ℝ, ∀ i N, ∀ z ∈ ball (0:ℂ) S.R, ‖diskStep S i N z‖ ≤ T := by
  obtain ⟨C,hC⟩ := rate
  have h : fam.hi ∈ fam.I := ⟨fam.lt.le,le_rfl⟩
  have u := real_in_disk S h
  refine ⟨C*(S.R+S.R),fun i N z hz => ?_⟩
  obtain ⟨df,b⟩ := hC i N
  have l := (convex_ball (0:ℂ) S.R).norm_image_sub_le_of_norm_deriv_le
    (fun _ hv => df.differentiableAt (isOpen_ball.mem_nhds hv)) b hz u
  rw [S.b_eq i N _ h] at l
  exact l.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (mem_ball_zero_iff.mp u).le (mem_ball_zero_iff.mp hz).le)) ((norm_nonneg _).trans (b z hz)))

def finiteFactor : Prop :=
  ∀ i N, ∃ A : ℝ, ∀ z ∈ ball (0:ℂ) S.R, ‖diskFactor S W i N z‖ ≤ A

theorem diskLists (rate : CouplingRate S) (cap : finiteFactor S W) :
    Nonempty (∀ i N, DiskList S W i N) := by
  obtain ⟨T,hT⟩ := diskStep_bound S rate
  apply Classical.nonempty_pi.mpr
  intro i
  apply Classical.nonempty_pi.mpr
  intro N
  obtain ⟨A,hA⟩ := cap i N
  have h : 0 ≤ A := (norm_nonneg _).trans (hA 0 (mem_ball_self S.pos))
  exact moment_nodes (hT i N) hA h _ ((ZA_eq fam fam.hi i N).1.le.trans (le_max_left _ _))

variable {S W}

theorem formula_moments (f : Formulas S W) (i N : ℕ) (z : ℂ) :
    S.F i N z = diskFactor S W i N z * (endpointA fam i N).tilt (diskStep S i N z) ∧
    S.FP i N z = diskFactor S W i N z * (endpointP fam i N).tilt (diskStep S i N z) := by
  have a := ordinary_tilt ((fam.tr fam.lo).lattice i N)
    ((fam.tr fam.hi).β_nonneg i N) (diskStep S i N z)
  have p := periodic_tilt ((fam.tr fam.lo).lattice i N)
    ((fam.tr fam.hi).β i N) (diskStep S i N z)
  have e : ((fam.tr fam.hi).β i N:ℂ) - diskStep S i N z = S.b i N z := sub_sub_cancel _ _
  rw [e] at a p
  rw [f.F_def,f.FP_def,diskFactor,mul_assoc,mul_assoc]
  exact ⟨congrArg (Complex.exp (-W i N z) * ·) a,congrArg (Complex.exp (-W i N z) * ·) p⟩

#print axioms XuGap.SelectedSector.diskStep
#print axioms XuGap.SelectedSector.diskFactor
#print axioms XuGap.SelectedSector.diskMass
#print axioms XuGap.SelectedSector.DiskList
#print axioms XuGap.SelectedSector.diskStep_bound
#print axioms XuGap.SelectedSector.finiteFactor
#print axioms XuGap.SelectedSector.diskLists
#print axioms XuGap.SelectedSector.formula_moments
end XuGap.SelectedSector
