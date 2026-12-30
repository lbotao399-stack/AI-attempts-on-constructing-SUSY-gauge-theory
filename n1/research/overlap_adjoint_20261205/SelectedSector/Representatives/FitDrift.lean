import SelectedSector.AlignedLevels

/-! The displacement at a shared level is estimated before choosing
the coupling in the longer history. Only the stationary prefix and
the original correction budget enter the endpoints. -/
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

def displacementAt (s : Fin (n+1)) (t : ℝ) : ℝ :=
  (solved P t s).re - P.x.re

theorem displacement_error (s : Fin (n+1)) {t : ℝ} (ht : |t| ≤ P.r 0/8) :
    |displacementAt P s t - t + ∑ j ∈ Finset.range s.val, (P.m j).re| ≤
      ∑ j ∈ Finset.range s.val, P.d j := by
  obtain ⟨hb,he⟩ := solved_spec P t (by simpa using ht)
  have hs := congrArg Complex.re (congrFun he s)
  simp only [phi,OriginalFit.c,centers,Complex.add_re,Complex.sub_re,Complex.ofReal_re,
    Complex.re_sum] at hs
  have e : displacementAt P s t - t + (∑ j ∈ Finset.range s.val, (P.m j).re) =
      ∑ j ∈ Finset.range s.val, (P.delta (solved P t) j).re := by
    unfold displacementAt
    linarith only [hs]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  have hjn := Finset.mem_range.mp hj
  refine (Complex.abs_re_le_norm _).trans (P.bound j (by omega) _ ?_)
  intro u _
  exact (hb u).trans_lt (by change P.r u.val < 3 * P.r u.val; linarith only [P.pos u.val])

theorem displacement_control (s : Fin (n+1)) {x y : ℝ}
    (hx : |x| ≤ P.r 0/8) (hy : |y| ≤ P.r 0/8) :
    |displacementAt P s y - displacementAt P s x - (y-x)| ≤ |y-x|/399 := by
  simpa [displacementAt,fitReading,sub_sub_sub_cancel_right] using
    fit_real_response P s 0 hx hy

theorem displacement_continuous (s : Fin (n+1)) {I : Set ℝ}
    (hi : ∀ t ∈ I, |t| ≤ P.r 0/8) : ContinuousOn (displacementAt P s) I := by
  refine LipschitzOnWith.continuousOn (K := ⟨400/399,by norm_num⟩) ?_
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy x hx
  simp only [Real.dist_eq,NNReal.coe_mk]
  have e := displacement_control P s (hi x hx) (hi y hy)
  have h := abs_add_le (displacementAt P s y - displacementAt P s x - (y-x)) (y-x)
  rw [sub_add_cancel] at h
  linarith only [e,h]

theorem drift_interval (s : Fin (n+1)) {C d B : ℝ}
    (hr : |(∑ j ∈ Finset.range s.val, (P.m j).re) + d| ≤ B)
    (hl : 1 ≤ d - B - ∑ j ∈ Finset.range s.val, P.d j)
    (hu : d + B + (∑ j ∈ Finset.range s.val, P.d j) ≤ C)
    {t : ℝ} (ht : |t| ≤ P.r 0/8) :
    t + 1 ≤ displacementAt P s t ∧ displacementAt P s t ≤ t + C := by
  have h := abs_le.mp (displacement_error P s ht)
  rw [abs_le] at hr
  constructor <;> linarith only [h.1,h.2,hr.1,hr.2,hl,hu]

theorem solved_real (hc : conjugate P.c = P.c)
    (hd : ∀ b j, P.delta (conjugate b) j = star (P.delta b j))
    {t : ℝ} (ht : |t| ≤ P.r 0/8) : conjugate (solved P t) = solved P t := by
  have hz : ‖(t:ℂ)‖ ≤ P.r 0/8 := by simpa using ht
  obtain ⟨hb,he⟩ := solved_spec P t hz
  refine (actual_fit P t hz).unique ⟨conjugate_box _ _ _ hc hb,?_⟩ ⟨hb,he⟩
  rw [conjugate_phi _ _ _ _ hc (by simp) hd,he]

#print axioms XuGap.SelectedSector.displacementAt
#print axioms XuGap.SelectedSector.displacement_error
#print axioms XuGap.SelectedSector.displacement_control
#print axioms XuGap.SelectedSector.displacement_continuous
#print axioms XuGap.SelectedSector.drift_interval
#print axioms XuGap.SelectedSector.solved_real
end XuGap.SelectedSector
