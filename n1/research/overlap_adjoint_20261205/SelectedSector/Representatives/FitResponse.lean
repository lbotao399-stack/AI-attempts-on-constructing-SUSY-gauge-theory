import XuGap.ActualU03HolomorphicFit948
import XuGap.ActualU03FitBounds948
import XuGap.ActualU03FitReality948

/-! Sharp finite-difference responses on the whole closed displacement
disk. The factor 2 multiplying κ is fixed by the bare gauge action. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948

open ActualU03UniformFit948 ActualU03HolomorphicFit948 ActualU03FitBounds948
open ActualU03TrajectoryResponse948 Metric Asymptotics
variable {n : ℕ} (P : OriginalFit n)
open ActualU03FitReality948

def fitReading (s : Fin (n+1)) (κ : ℝ) (z : ℂ) : ℂ :=
  solved P z s - 2 * (κ : ℂ)

theorem fit_response (s : Fin (n+1)) (κ : ℝ) {z w : ℂ}
    (hz : ‖z‖ ≤ P.r 0/8) (hw : ‖w‖ ≤ P.r 0/8) :
    ‖fitReading P s κ w - fitReading P s κ z - (w-z)‖ ≤ ‖w-z‖/399 := by
  obtain ⟨bz,ez⟩ := solved_spec P z hz
  obtain ⟨bw,ew⟩ := solved_spec P w hw
  have e := response _ _ _ z w _ _ bz bw ez ew (actual_lip P z)
  rw [fitReading,fitReading,sub_sub_sub_cancel_right]
  exact (norm_le_pi_norm (solved P w - solved P z - fun _ => w-z) s).trans e

theorem fit_lip (s : Fin (n+1)) (κ : ℝ) {z w : ℂ}
    (hz : ‖z‖ ≤ P.r 0/8) (hw : ‖w‖ ≤ P.r 0/8) :
    ‖fitReading P s κ w - fitReading P s κ z‖ ≤ (400/399:ℝ) * ‖w-z‖ := by
  have h := norm_add_le (fitReading P s κ w - fitReading P s κ z - (w-z)) (w-z)
  rw [sub_add_cancel] at h
  linarith [fit_response P s κ hz hw]

theorem fit_real_response (s : Fin (n+1)) (κ : ℝ) {x y : ℝ}
    (hx : |x| ≤ P.r 0/8) (hy : |y| ≤ P.r 0/8) :
    |(fitReading P s κ y).re - (fitReading P s κ x).re - (y-x)| ≤ |y-x|/399 := by
  have h := fit_response P s κ (z := x) (w := y) (by simpa using hx) (by simpa using hy)
  have he := (Complex.abs_re_le_norm _).trans h
  simpa only [Complex.sub_re,Complex.ofReal_re,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] using he

theorem fit_real_rate (s : Fin (n+1)) (κ : ℝ) {x y : ℝ}
    (hx : |x| ≤ P.r 0/8) (hy : |y| ≤ P.r 0/8) (h : x ≤ y) :
    (398/399:ℝ) * (y-x) ≤ (fitReading P s κ y).re - (fitReading P s κ x).re ∧
    (fitReading P s κ y).re - (fitReading P s κ x).re ≤ (400/399:ℝ) * (y-x) := by
  have he := fit_real_response P s κ hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le] at he
  constructor <;> linarith [he.1,he.2]

theorem fit_real (hc : conjugate P.c = P.c)
    (hd : ∀ b j, P.delta (conjugate b) j = star (P.delta b j))
    (s : Fin (n+1)) (κ : ℝ) {x : ℝ} (hx : |x| ≤ P.r 0/8) :
    ((fitReading P s κ x).re : ℂ) = fitReading P s κ x := by
  have h : ‖(x:ℂ)‖ ≤ P.r 0/8 := by simpa using hx
  obtain ⟨hb,he⟩ := solved_spec P x h
  have hr := unique_fit_real _ _ _ _ _ hc (by simp) hd hb he
    (fun _ h₁ h₂ => (actual_fit P x h).unique ⟨h₁,h₂⟩ ⟨hb,he⟩) s
  apply Complex.ext
  · rfl
  · simp [fitReading,hr]

#print axioms XuGap.SelectedSector.fitReading
#print axioms XuGap.SelectedSector.fit_response
#print axioms XuGap.SelectedSector.fit_lip
#print axioms XuGap.SelectedSector.fit_real_response
#print axioms XuGap.SelectedSector.fit_real_rate
#print axioms XuGap.SelectedSector.fit_real
end XuGap.SelectedSector
