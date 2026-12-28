import Mathlib
namespace XuGap.NativeChartPartition947
noncomputable section
open scoped BigOperators
open Real Set

def chartCenter (b:Bool):ℝ := if b then 1/2 else 0

def chartGate (b:Bool) (t:ℝ):ℝ :=
  expNegInvGlue (1/2+Real.cos (2*Real.pi*(t-chartCenter b)))

theorem chartGate_nonneg (b:Bool) (t:ℝ) : 0≤chartGate b t :=expNegInvGlue.nonneg _

theorem chartGate_contDiff (b:Bool) (k:ℕ∞) : ContDiff ℝ k (chartGate b) := by
  unfold chartGate
  exact expNegInvGlue.contDiff.comp (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem chartGate_periodic (b:Bool) : Function.Periodic (chartGate b) 1 := by
  intro t
  unfold chartGate
  rw [show 2*Real.pi*(t+1-chartCenter b)=2*Real.pi*(t-chartCenter b)+2*Real.pi by ring,Real.cos_add_two_pi]

theorem chartGate_antipodal (t:ℝ) : chartGate true t=expNegInvGlue (1/2-Real.cos (2*Real.pi*t)) := by
  unfold chartGate chartCenter
  simp only [ite_true]
  rw [show 2*Real.pi*(t-1/2)=2*Real.pi*t-Real.pi by ring,Real.cos_sub_pi]
  ring_nf

def chartSquareSum (t:ℝ):ℝ:=chartGate false t^2+chartGate true t^2

theorem chartSquareSum_pos (t:ℝ) : 0<chartSquareSum t := by
  unfold chartSquareSum
  by_cases hc:0≤Real.cos (2*Real.pi*t)
  · have h0:0<chartGate false t:=by
      unfold chartGate chartCenter
      apply expNegInvGlue.pos_of_pos
      simpa using (show 0<1/2+Real.cos (2*Real.pi*t) by linarith)
    positivity
  · have h1:0<chartGate true t:=by
      rw [chartGate_antipodal]
      exact expNegInvGlue.pos_of_pos (by linarith)
    positivity

def chartAxisCutoff (b:Bool) (t:ℝ):ℝ:=chartGate b t/Real.sqrt (chartSquareSum t)

theorem chartAxisCutoff_contDiff (b:Bool) (k:ℕ∞) : ContDiff ℝ k (chartAxisCutoff b) := by
  have hS : ContDiff ℝ k chartSquareSum := (chartGate_contDiff false k |>.pow 2).add (chartGate_contDiff true k |>.pow 2)
  have hs : ContDiff ℝ k (fun t=>Real.sqrt (chartSquareSum t)):=hS.sqrt (fun t=>(chartSquareSum_pos t).ne')
  exact (chartGate_contDiff b k).div hs (fun t=>(Real.sqrt_pos.2 (chartSquareSum_pos t)).ne')

theorem chartAxisCutoff_periodic (b:Bool) : Function.Periodic (chartAxisCutoff b) 1 := by
  intro t
  unfold chartAxisCutoff chartSquareSum
  rw [chartGate_periodic b t,chartGate_periodic false t,chartGate_periodic true t]

theorem chartAxisCutoff_sq_sum (t:ℝ) : ∑ b:Bool,(chartAxisCutoff b t)^2=1 := by
  unfold chartAxisCutoff
  rw [Fintype.sum_bool,div_pow,div_pow,←add_div,Real.sq_sqrt (chartSquareSum_pos t).le]
  rw [add_comm (chartGate true t^2) (chartGate false t^2)]
  change chartSquareSum t/chartSquareSum t=1
  exact div_self (chartSquareSum_pos t).ne'

/-- In the chart's centered local lift the support lies strictly
inside radius 1/3, providing a true positive buffer to radius 1/2. -/
theorem chartAxisCutoff_support (b:Bool) (t:ℝ)
    (hcenter:|t-chartCenter b|≤1/2) (h:chartAxisCutoff b t≠0) : |t-chartCenter b|<1/3 := by
  by_contra! hfar
  have hcos : Real.cos (2*Real.pi*(t-chartCenter b))≤ -1/2:=by
    have hq : 2*Real.pi/3 ≤ 2*Real.pi*|t-chartCenter b|:=by nlinarith only [hfar,Real.pi_pos]
    have hπ : 2*Real.pi*|t-chartCenter b|≤Real.pi:=by nlinarith only [hcenter,Real.pi_pos]
    have ha : 2*Real.pi/3∈Icc (0:ℝ) Real.pi:=⟨by positivity,by linarith [Real.pi_pos]⟩
    have hb : 2*Real.pi*|t-chartCenter b|∈Icc (0:ℝ) Real.pi:=⟨by positivity,hπ⟩
    have hh:=Real.strictAntiOn_cos.antitoneOn ha hb hq
    have hval : Real.cos (2*Real.pi/3) = -1/2 := by
      rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
      ring
    rw [hval] at hh
    rw [←Real.cos_abs,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    exact hh
  apply h
  unfold chartAxisCutoff chartGate
  rw [expNegInvGlue.zero_of_nonpos (by linarith),zero_div]

end
end XuGap.NativeChartPartition947
#print axioms XuGap.NativeChartPartition947.chartGate_nonneg
#print axioms XuGap.NativeChartPartition947.chartGate_contDiff
#print axioms XuGap.NativeChartPartition947.chartGate_periodic
#print axioms XuGap.NativeChartPartition947.chartGate_antipodal
#print axioms XuGap.NativeChartPartition947.chartSquareSum_pos
#print axioms XuGap.NativeChartPartition947.chartAxisCutoff_contDiff
#print axioms XuGap.NativeChartPartition947.chartAxisCutoff_periodic
#print axioms XuGap.NativeChartPartition947.chartAxisCutoff_sq_sum
#print axioms XuGap.NativeChartPartition947.chartAxisCutoff_support
