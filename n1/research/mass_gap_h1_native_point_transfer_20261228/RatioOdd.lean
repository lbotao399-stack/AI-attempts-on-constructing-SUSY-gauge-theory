import D4Bridge.RatioPrice
import D4Bridge.RatioShell
import XuGap.SpinTurn

/-! The odd estimate follows from Ward locality with a uniform constant. The band index is selected after fixing the transfer ratio and before letting E tend to zero. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {X : ContinuumSector S Λ ι} {O : Set Momentum} {p q : Bool}
    {F : CoreField S.resolution.smooth} {A B : H →L[ℂ] H} {d r R : ℝ} {e : GapScale}

    {m k : ℕ} {C K : ℝ} {D Y : ℝ → H →L[ℂ] H}
theorem ratio_exponent {τ : ℝ} (ht : 0 < τ) (c K : ℝ) :
    2 * (c * (‖(boostFactor τ (2+1/2))⁻¹‖ * (K*τ))) =
      2*c*K * τ^((7:ℝ)/2) := by
  rw [boostFactor,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    one_div,Real.log_inv,neg_mul,Real.exp_neg,inv_inv,← Real.rpow_def_of_pos ht,
    show (7:ℝ)/2 = (2+1/2)+1 by norm_num,Real.rpow_add_one ht.ne']
  ring

theorem fine_of_ward (w : WardLocality X.fields) : fineOdd X := by
  intro f R hR hf r m C
  obtain ⟨b,hb⟩ := actualFixedTransferTime_undo (H:=H) hR
  let K := √(inputCost X m C b * ratioCost (r+b.rOut) R)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hc := shellCost_nonneg f
  refine ⟨2*shellCost f*K,by positivity,?_⟩
  intro e D Y _ cy h a t s hs hs'
  obtain ⟨n,hn⟩ := ratio_index e hs
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num),ratio_price w hs hR h a b n]
    with E hE hp
  have he := hE.1
  have ht := mul_pos hs he
  have hu := (mul_le_of_le_one_left he.le hs').trans hE.2
  obtain ⟨P,hP⟩ := t (s*E) ht hu
  have hk : 0 ≤ K * (s*E) := mul_nonneg hK ht.le
  have hz := boostFactor_ne (s*E) (2+1/2)
  have lo := hb S (E*e) (mul_pos he e.property.1).le (ratioTime P e)
    (D E) f ((s*E)*e) (ratio_support P e ht hu hf)
  have hi := ratio_shell P hz ht hu he (show 0 < 1+(n:ℝ) by positivity) (hn E he)
    hP cy hR hf b hk hp
  rw [slice_physical]
  exact (lo.trans (mul_le_mul_of_nonneg_left hi (by norm_num))).trans_eq
    (ratio_exponent ht (shellCost f) K)

#print axioms XuGap.NativeSchwartz.ratio_exponent
#print axioms XuGap.NativeSchwartz.fine_of_ward
end XuGap.NativeSchwartz
