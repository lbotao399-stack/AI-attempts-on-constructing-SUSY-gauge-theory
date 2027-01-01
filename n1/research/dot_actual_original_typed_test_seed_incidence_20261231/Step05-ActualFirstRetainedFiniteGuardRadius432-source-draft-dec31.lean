import OriginalActualPhysicalRowsBuild851

/-! Exact finite potentially relevant original relaxed selector.
Actual chord is bounded by 2 so far tests whose deterministic
threshold is already >=2 are automatic. Keep all potentially
nonautomatic tests, independent of numerical ell/M support. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalRowsBuild851
variable {I:Type}[Fintype I][DecidableEq I]

def actualFirstPotentialRelaxedTests432 (t rsel:ℝ)(d:I→I→ℝ)(p:I):Finset I:=
  Finset.univ.filter fun q=>t*Real.exp (d p q/rsel)<2

theorem actualFirstRetainedFiniteTests432
    (t rsel:ℝ)(d:I→I→ℝ)(r:I→ℝ)(p:I)(hr:∀q,r q≤2):
    retained t rsel d r p=true↔
      ∀q∈actualFirstPotentialRelaxedTests432 t rsel d p,
        r q≤t*Real.exp (d p q/rsel):=by
  rw [retained_iff]
  constructor
  · intro h q _
    exact h q
  · intro h q
    by_cases hq:q∈actualFirstPotentialRelaxedTests432 t rsel d p
    · exact h q hq
    · have hfar:2≤t*Real.exp (d p q/rsel):=by
        have hnot:¬t*Real.exp (d p q/rsel)<2:=by
          simpa [actualFirstPotentialRelaxedTests432] using hq
        exact le_of_not_gt hnot
      exact (hr q).trans hfar

theorem actualFirstRelaxedTestsFar432
    (t rsel:ℝ)(ht:0<t)(hs:0<rsel)(d:I→I→ℝ)(p q:I)
    (hfar:rsel*Real.log (2/t)≤d p q):
    q∉actualFirstPotentialRelaxedTests432 t rsel d p:=by
  have hh:Real.log (2/t)≤d p q/rsel:=(le_div_iff₀ hs).mpr (by simpa [mul_comm] using hfar)
  have he:2/t≤Real.exp (d p q/rsel):=by
    rw [←Real.exp_log (div_pos (by norm_num : (0:ℝ)<2) ht)]
    exact Real.exp_le_exp.mpr hh
  have h2:2≤t*Real.exp (d p q/rsel):=by
    have hm:=mul_le_mul_of_nonneg_left he ht.le
    rwa [show t*(2/t)=2 by field_simp] at hm
  simp [actualFirstPotentialRelaxedTests432,not_lt.mpr h2]

/-- Actual same selected branch when every potentially relevant
original test stays strictly below its threshold on a common chart.
No derivative of Boolean selector; it is identically true there. -/
theorem actualFirstRetainedStrictLocal432
    (t rsel:ℝ)(d:I→I→ℝ)(r:I→ℝ)(p:I)(hr:∀q,r q≤2)
    (hsmall:∀q∈actualFirstPotentialRelaxedTests432 t rsel d p,
      r q<t*Real.exp (d p q/rsel)):
    retained t rsel d r p=true:=
  (actualFirstRetainedFiniteTests432 t rsel d r p hr).mpr
    (fun q hq=>(hsmall q hq).le)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRetainedFiniteTests432
