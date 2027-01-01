import Step05ActualFirstHeldNativeRawSmallLog432

/-! Exact native raw-coordinate center for the original physical
used Gaussian reconstruction. At the strict protected held links,
the score's inverse coordinate is literally the original z;
all other Used coordinates remain z by the original mixed rule.
No arbitrary chart, no independent covariance or proof at all z. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable {n:ℕ}[NeZero n]{I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) RR)
    (y:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(used:Finset I)
    (z:used→ℝ)(unused:I→ℝ)(held:Finset (Link n))

theorem actualNativeHeldGaussianCenter432(hy:0<y)
    (hfree:∀e∈held,frozen e=false)
    (hsmall:∀e∈held,Real.sqrt (∑d:Fin 3,
      (actualHeldCoordinate w A (Real.sqrt y)⁻¹
        (actualHeldCompletion used z unused) (e,d))^2)<Real.pi/2):
    (fun i:used=>if (w.loc i.val).1∈held then
      Real.sqrt y*(actualOldSmallLog432
        (actualHeldNativeField w A (Real.sqrt y)⁻¹ Ubar UF frozen
          (actualHeldCompletion used z unused) (w.loc i.val).1*
          (Ubar (w.loc i.val).1)⁻¹) (w.loc i.val).2-w.mean A i.val)
      else z i)=z:=by
  funext i
  by_cases hi:(w.loc i.val).1∈held
  · rw [if_pos hi,actualFirstHeldNativeRawSmallLog432 w A (Real.sqrt y)⁻¹
      Ubar UF frozen used z unused i (hfree _ hi) (hsmall _ hi)]
    rw [add_sub_cancel_left,←mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.2 hy).ne',one_mul]
  · exact if_neg hi

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeHeldGaussianCenter432

