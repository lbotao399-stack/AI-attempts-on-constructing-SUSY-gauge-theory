import Su2Network.Wilson

/-! The signed binomial calculus sums whole, tilted background powers before inserting perturbations. -/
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

variable [NeZero n] {d : Window}

theorem change_product {I J K : Type} [Fintype J] [Fintype K] [Nonempty J]
    {x : I → Site n} {y : J → Site n} {z : K → Site n}
    {F : Chart n → Matrix I J ℂ} {G : Chart n → Matrix J K ℂ}
    {A : Matrix I J ℂ} {B : Matrix J K ℂ} {a b p q : ℝ}
    (h : Rows d x y (fun _ => A) a) (k : Rows d y z (fun _ => B) b)
    (hf : Rows d x y (fun u => F u - A) p) (hg : Rows d y z (fun u => G u - B) q) :
    Rows d x z (fun u => F u * G u - A * B) (p*(q+b)+a*q) := by
  apply ((hf.mul (hg.add k)).add (h.mul hg)).congr
  intro u _
  rw [sub_add_cancel,Matrix.sub_mul,Matrix.mul_sub]
  abel

def slackCost (s : ℝ) :=
  (wilsonCost s * (1 + 9 * slotCost s) + 9 * slotCost s * wilsonCost s) / 256

theorem slackCost_pos {s : ℝ} (h : 0 < s) : 0 < slackCost s := by
  have ha := wilsonCost_pos h
  have hb := cost_pos h
  unfold slackCost
  positivity

variable {β : ℝ} {U : Config n}

theorem slack_rows (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hd : 2*d.rate ≤ 1/16384) (hs : chargeRate d.rate * d.radius ≤ 1/2)
    (hw : wilsonCost d.rate * d.radius ≤ 1) :
    FineRows d (fun u => slack (wilson (move U u)) - slack (wilsonH U))
      (slackCost d.rate * d.radius) := by
  have hb := base_H h hd
  have hf := wilson_rows U hs
  have hh := change_product hb hb hf hf
  refine ((hh.scale (-(1/256):ℂ)).congr ?_).mono ?_
  · intro u _
    rw [slack,slack,sq,sq,sub_sub_sub_cancel_left,neg_smul,smul_sub,neg_sub]
  rw [norm_neg,show ‖(1/256:ℂ)‖=1/256 by norm_num]
  have ht := mul_le_mul_of_nonneg_left hw
    (mul_nonneg (wilsonCost_pos d.rate_pos).le d.radius_pos.le)
  unfold slackCost
  linarith

def radicalCost (s : ℝ) := 4096 * slotCost s ^ 2 * slackCost s * 2048

theorem radicalCost_pos {s : ℝ} (h : 0 < s) : 0 < radicalCost s := by
  have ha := slackCost_pos h
  have hb := cost_pos h
  unfold radicalCost
  positivity

theorem radical_rows (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hd : 2*d.rate ≤ 1/16384) (hs : chargeRate d.rate * d.radius ≤ 1/2)
    (hw : wilsonCost d.rate * d.radius ≤ 1)
    (hp : 4096*slotCost d.rate*(slackCost d.rate*d.radius) ≤ 1)
    (hr : 6*d.radius ≤ 1/32768) :
    FineRows d (fun u => radical (slack (wilson (move U u))) - radical (slack (wilsonH U)))
      (radicalCost d.rate * d.radius) := by
  have ht := d.radius_pos
  have he : ‖slack (wilsonH U)‖ ≤ 1023/1024 := (sharp_slack h).trans (by norm_num)
  have ha := binomial_difference (P:=fun u => slack (wilson (move U u)))
    (cost_pos d.rate_pos).le (mul_nonneg (slackCost_pos d.rate_pos).le ht.le)
    hp (base_slack h hd) (slack_rows h hd hs hw) he
    (fun u hu => (plain_ball h ((move_close U u hu (by linarith)).trans hr)).2)
  apply ha.mono
  exact le_of_eq (by unfold radicalCost; ring)

end XuGap.Su2Construction.Network
end
