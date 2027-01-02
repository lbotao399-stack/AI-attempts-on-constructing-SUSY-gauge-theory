import SelectedSector.OriginalCenters
import SelectedSector.TailAnalytic

/-! Construct the original packet from the signed readings and
the analytic corrections on the enlarged finer boxes. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03RadiusBudget948 ActualU03SuperlogDelay948
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948
open ActualU03FitReality948 ActualU03CauchyLine948
open Metric

variable {P : Plateaus} {Cg Cf E x C κ : ℝ} {i N K : ℕ}
    (S : StationaryData P Cg Cf E)
    (A : Delayed x (11 * Real.log P.L₁ / (3 * Real.pi^2)) C K)

abbrev StationaryData.corrections (x C : ℝ) (i N : ℕ) :=
  TrialCorrection N (S.center x i N)
    (fun s => ActualU03RadiusBudget948.radius
      (x+s.val*(11*Real.log P.L₁/(3*Real.pi^2))))
    (fun j => correction C (x+j*(11*Real.log P.L₁/(3*Real.pi^2))))

variable (D : S.corrections x C i N)

def StationaryData.packet : OriginalFit N where
  x := x
  m j := S.increment i N j
  r s := ActualU03RadiusBudget948.radius (x+s*(11*Real.log P.L₁/(3*Real.pi^2)))
  d j := correction C (x+j*(11*Real.log P.L₁/(3*Real.pi^2)))
  delta := D.extended
  pos := A.all_budget.1
  mono := A.all_budget.2.1
  nonnegD := A.nonneg
  step s := A.all_budget.2.2.1 s.val
  sum s := A.all_budget.2.2.2 s.val
  bound j hj b hb := by
    rw [D.same hj hb]
    exact D.bound j hj b hb
  hol j hj _ hb _ hb' _ ht hne :=
    D.disk (fun s => A.all_budget.1 s.val) hj
      (fun s hs => A.all_budget.2.1 (j+1) s.val hs) hb hb' ht hne

theorem StationaryData.real_delta (b : Trial N) (j : ℕ) :
    (S.packet A D).delta (conjugate b) j = star ((S.packet A D).delta b j) :=
  D.reflected (S.center_real x i N) b j

theorem StationaryData.packet_inside (b : Trial N)
    (hb : b ∈ box (S.packet A D).c (S.packet A D).R) (j : ℕ) (hj : j < N) :
    (S.packet A D).delta b j = D.delta b j := by
  apply D.same hj
  intro s _
  exact (hb s).trans_lt (by
    change (S.packet A D).r s.val < 3 * (S.packet A D).r s.val
    linarith only [(S.packet A D).pos s.val])

def StationaryData.tuning (hm : 2*κ+(2*Cg+2*Cf+8*E) < x/2) : Tuning N x 0 κ where
  packet := S.packet A D
  base := rfl
  centered := S.center_real _ _ _
  realCorrection := S.real_delta A D
  displacement := by rw [abs_zero]; exact div_pos ((S.packet A D).pos 0) (by norm_num)
  margin := S.margin A hm i N

#print axioms XuGap.SelectedSector.StationaryData.corrections
#print axioms XuGap.SelectedSector.StationaryData.packet
#print axioms XuGap.SelectedSector.StationaryData.real_delta
#print axioms XuGap.SelectedSector.StationaryData.packet_inside
#print axioms XuGap.SelectedSector.StationaryData.tuning
end XuGap.SelectedSector
