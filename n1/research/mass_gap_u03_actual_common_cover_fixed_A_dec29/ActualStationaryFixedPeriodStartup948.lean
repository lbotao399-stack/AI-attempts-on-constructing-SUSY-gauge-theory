import XuGap.ActualStationaryFixedPeriodFullArray948

/-! The microscopic leading bare source is the same, but the
actual lifted list can still have a startup winding tail.
Keep that tail as the final forcing step, rather than assuming
the microscopic comparison is zero. -/
noncomputable section
namespace XuGap.ActualStationaryFixedPeriodStartup948
open XuGap.ActualStationaryFixedPeriodFullArray948

theorem actual_fixed_A_with_startup (H D T G:ℕ→ℝ) (c:ℝ) (hc:0<c)
    (hT:1≤T 0) (hg:∀j,2*T j≤T (j+1)) (hG:∀j,0≤G j)
    (hprice:∀j,G j≤Real.exp (c*T j/8))
    (hD:∀j,0≤D j) (N:ℕ)
    (hstartup:H N+D N≤G N*Real.exp (-c*T N))
    (hstep:∀j<N,H j+D j≤G j*(H (j+1)+Real.exp (-c*T j))):
    H 0+D 0≤Real.exp (-(3*c/4)*T 0)/(1-Real.exp (-(3*c/4))):=by
  let H'(j:ℕ):ℝ:=if j≤N then H j else 0
  let D'(j:ℕ):ℝ:=if j≤N then D j else 0
  have hD'(j:ℕ):0≤D' j:=by
    unfold D'
    split <;> simp [hD]
  have hN:H' (N+1)+D' (N+1)≤0:=by simp [H',D']
  have hstep'(j:ℕ)(hj:j<N+1):
      H' j+D' j≤G j*(H' (j+1)+Real.exp (-c*T j)):=by
    by_cases he:j<N
    · have hj':j≤N:=by omega
      have hs:j+1≤N:=by omega
      simpa [H',D',hj',hs] using hstep j he
    · have heq:j=N:=by omega
      subst j
      simpa [H',D'] using hstartup
  have h:=actual_fixed_A_full_array H' D' T G c hc hT hg hG hprice hD' (N+1) hN hstep'
  simpa [H',D'] using h

end XuGap.ActualStationaryFixedPeriodStartup948
end
#print axioms XuGap.ActualStationaryFixedPeriodStartup948.actual_fixed_A_with_startup
