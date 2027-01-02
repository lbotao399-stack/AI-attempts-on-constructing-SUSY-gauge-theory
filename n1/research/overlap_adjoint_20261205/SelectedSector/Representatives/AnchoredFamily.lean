import SelectedSector.VaryTrajectory
import SelectedSector.FitResponse

/-! One trajectory at the left endpoint determines the entire family
from the same packets. Outside the requested interval the trajectory
is set to the left endpoint, since that extension is unused. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948

open ActualU03UniformFit948 ActualU03HolomorphicFit948 ActualU03FitBounds948
open ActualU03TrajectoryResponse948 Metric Asymptotics
open LatticeGap ActualU03FitReality948

structure FitInterval (tr : Trajectory) where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  pack : ℕ → ∀ N, OriginalFit N
  κ : ℝ
  room : ∀ i N, ∀ δ ∈ Icc lo hi, |δ| ≤ (pack i N).r 0/8
  anchor : ∀ i N, (fitReading (pack i N) (Fin.last N) κ lo).re = tr.β i N
  centered : ∀ i N, conjugate (pack i N).c = (pack i N).c
  realCorrection : ∀ i N b j, (pack i N).delta (conjugate b) j = star ((pack i N).delta b j)

variable {tr : Trajectory} (A : FitInterval tr)

def FitInterval.coupling (δ : ℝ) (i N : ℕ) : ℝ :=
  if δ ∈ Icc A.lo A.hi then (fitReading (A.pack i N) (Fin.last N) A.κ δ).re else tr.β i N

theorem FitInterval.rate (i N : ℕ) {x y : ℝ} (hx : x ∈ Icc A.lo A.hi)
    (hy : y ∈ Icc A.lo A.hi) (h : x ≤ y) :
    (398/399:ℝ)*(y-x) ≤ A.coupling y i N - A.coupling x i N ∧
    A.coupling y i N - A.coupling x i N ≤ (400/399:ℝ)*(y-x) := by
  rw [coupling,coupling,if_pos hy,if_pos hx]
  exact fit_real_rate _ _ _ (A.room i N x hx) (A.room i N y hy) h

theorem FitInterval.range (δ : ℝ) (i N : ℕ) :
    tr.β i N ≤ A.coupling δ i N ∧
    A.coupling δ i N ≤ tr.β i N + (400/399:ℝ)*(A.hi-A.lo) := by
  have ht := A.lt
  by_cases h : δ ∈ Icc A.lo A.hi
  · have h₀ : A.lo ∈ Icc A.lo A.hi := left_mem_Icc.mpr ht.le
    have ha := A.rate i N h₀ h h.1
    have e : A.coupling A.lo i N = tr.β i N := by rw [coupling,if_pos h₀,A.anchor]
    rw [e] at ha
    constructor <;> linarith [h.1,h.2,ha.1,ha.2]
  · rw [coupling,if_neg h]
    exact ⟨le_rfl,by linarith⟩

def FitInterval.family : CouplingFamily where
  lo := A.lo
  hi := A.hi
  lt := A.lt
  tr δ := variedTrajectory tr (A.coupling δ) (A.range δ)
  a_common _ _ := rfl
  side_common _ _ := rfl
  rate := ⟨398/399,by norm_num,400/399,fun i N _ hx _ hy h => A.rate i N hx hy h⟩

theorem FitInterval.agree (i N : ℕ) (δ : ℝ) (hδ : δ ∈ Icc A.lo A.hi) :
    fitReading (A.pack i N) (Fin.last N) A.κ δ = ((A.family.tr δ).β i N : ℂ) := by
  change _ = (A.coupling δ i N : ℂ)
  rw [coupling,if_pos (show δ ∈ Icc A.lo A.hi from hδ)]
  exact (fit_real _ (A.centered i N) (A.realCorrection i N) _ _ (A.room i N δ hδ)).symm

theorem FitInterval.identical (δ : ℝ) :
    (A.family.tr δ).lattice = tr.lattice ∧ (A.family.tr δ).a = tr.a ∧
    (A.family.tr δ).side = tr.side ∧ (A.family.tr δ).m = tr.m :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms XuGap.SelectedSector.FitInterval
#print axioms XuGap.SelectedSector.FitInterval.coupling
#print axioms XuGap.SelectedSector.FitInterval.rate
#print axioms XuGap.SelectedSector.FitInterval.range
#print axioms XuGap.SelectedSector.FitInterval.family
#print axioms XuGap.SelectedSector.FitInterval.agree
#print axioms XuGap.SelectedSector.FitInterval.identical
end XuGap.SelectedSector
