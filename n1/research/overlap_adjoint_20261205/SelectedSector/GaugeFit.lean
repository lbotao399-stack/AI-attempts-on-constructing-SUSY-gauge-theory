import XuGap.ActualU03FitReality948

/-! The real fitted plaquette coefficient of Trajectory (3)-(4).
The holomorphic correction estimates stay in the imported packet.
At no point is a fitted vector a further input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03FitReality948
open ActualU03TrajectoryResponse948
variable {n : ℕ} {x δ κ : ℝ}

structure Tuning (n : ℕ) (x δ κ : ℝ) where
  packet : OriginalFit n
  base : packet.x = x
  centered : conjugate packet.c = packet.c
  realCorrection : ∀ b j, packet.delta (conjugate b) j = star (packet.delta b j)
  displacement : |δ| < packet.r 0 / 8
  margin : 2*κ + packet.r n < (packet.c (Fin.last n)).re

variable (T : Tuning n x δ κ)

theorem Tuning.unique : ∃! b, b ∈ box T.packet.c T.packet.R ∧
    phi T.packet.c δ T.packet.delta b = b :=
  actual_fit T.packet _ (by simpa only [Complex.norm_real,Real.norm_eq_abs] using T.displacement.le)

def Tuning.beta : Trial n := Classical.choose T.unique.exists

theorem Tuning.fit : T.beta ∈ box T.packet.c T.packet.R ∧
    phi T.packet.c δ T.packet.delta T.beta = T.beta :=
  Classical.choose_spec T.unique.exists

theorem Tuning.real (j : Fin (n+1)) : (T.beta j).im = 0 :=
  unique_fit_real _ _ _ _ _ T.centered (by simp) T.realCorrection T.fit.1 T.fit.2
    (fun b h z => T.unique.unique ⟨h,z⟩ T.fit) j

theorem Tuning.target : T.beta 0 = ((x+δ:ℝ):ℂ) := by
  rw [actual_fit_initial _ _ _ _ _ T.fit.2,T.base,Complex.ofReal_add]

theorem Tuning.consecutive (j : Fin n) :
    T.beta j.castSucc = T.beta j.succ + T.packet.m j.val - T.packet.delta T.beta j.val :=
  actual_adjacent _ _ _ _ _ T.fit.2 j

def Tuning.bare : ℝ := (T.beta (Fin.last n)).re - 2*κ

theorem Tuning.bare_pos : 0 < T.bare := by
  have h := (Complex.re_le_norm (T.packet.c (Fin.last n)-T.beta (Fin.last n))).trans
    ((norm_sub_rev _ _).le.trans (T.fit.1 (Fin.last n)))
  rw [Complex.sub_re] at h
  change _ ≤ T.packet.r n at h
  unfold bare
  linarith [T.margin]

theorem Tuning.bare_eq : (T.bare:ℂ) =
    ↑(x+δ) - 2*(κ:ℂ) - (∑ j ∈ Finset.range n, T.packet.m j) +
      ∑ j ∈ Finset.range n, T.packet.delta T.beta j := by
  have hs : ((T.beta (Fin.last n)).re:ℂ) = T.beta (Fin.last n) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im,T.real]
  have he := congrFun T.fit.2 (Fin.last n)
  simp only [phi,OriginalFit.c,centers,Fin.val_last,T.base] at he
  rw [bare,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,hs,← he]
  push_cast
  ring

#print axioms XuGap.SelectedSector.Tuning
#print axioms XuGap.SelectedSector.Tuning.unique
#print axioms XuGap.SelectedSector.Tuning.beta
#print axioms XuGap.SelectedSector.Tuning.fit
#print axioms XuGap.SelectedSector.Tuning.real
#print axioms XuGap.SelectedSector.Tuning.target
#print axioms XuGap.SelectedSector.Tuning.consecutive
#print axioms XuGap.SelectedSector.Tuning.bare
#print axioms XuGap.SelectedSector.Tuning.bare_pos
#print axioms XuGap.SelectedSector.Tuning.bare_eq
end XuGap.SelectedSector
