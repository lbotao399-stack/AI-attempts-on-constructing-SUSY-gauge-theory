import Su2Network.Hopping

/-! Order of the two Wilson projectors and the chirality factor is kept before any norm is taken. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {d : Window} {b : ℝ}

def wilsonCost (s : ℝ) := slotCost s * (4 * (hopCost s + slotCost s * hopCost s))

theorem wilsonCost_pos {s : ℝ} (h : 0 < s) : 0 < wilsonCost s := by
  have h₁ := cost_pos h
  have := hopCost_pos s
  unfold wilsonCost
  positivity

theorem chiral_rows (d : Window) :
    FineRows d (fun _ => chir (n:=n)) (slotCost d.rate) :=
  base_spin d _ grading_norm.le

theorem half_rows {μ : Fin 4} {F G : Chart n → Op n} (h : FineRows d F b) (k : FineRows d G b) :
    FineRows d (fun u => (-(1/2):ℂ) • (F u + G u) +
      (liftSpin (n:=n) (gammaSpin μ)) * ((1/2:ℂ) • (F u - G u))) (b + slotCost d.rate*b) := by
  have hh := ((h.add k).scale (-(1/2):ℂ)).add
    ((base_spin d _ (gamma (n:=n) μ).le).mul ((h.sub k).scale (1/2:ℂ)))
  apply hh.mono
  norm_num
  exact le_of_eq (by ring)

theorem wilson_rows (U : Config n) (hs : chargeRate d.rate * d.radius ≤ 1/2) :
    FineRows d (fun u => wilson (move U u) - wilsonH U) (wilsonCost d.rate * d.radius) := by
  have hh := Rows.finite (fun μ => half_rows (μ:=μ) (hop_rows U μ hs).1 (hop_rows U μ hs).2)
  apply Rows.mono ((chiral_rows d).mul hh |>.congr ?_)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by unfold wilsonCost; ring)
  intro u _
  rw [← wilson_actual,wilson,wilson,Weighted.kernel,Weighted.kernel,← mul_sub,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro μ _
  rw [add_sub_add_comm,sub_sub_sub_cancel_left,← mul_sub,← smul_sub,← smul_sub]
  congr 1
  · rw [neg_smul,← smul_neg]
    congr 1
    abel
  congr 2
  abel

end XuGap.Su2Construction.Network
end
