import ActualHistoryAnalyticDivFTC432
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Actual removable divisor denominator is nonzero on the intended
complex principal coordinate strip |Re p_i|<2pi for both signs. The
coordinate can be complex and can be zero; no real-only pole theorem.
Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set

theorem actualHistQComplexCoordinateZero432 (z:ℂ)(hz:|z.re|<2*Real.pi):
    Complex.exp (Complex.I*z)-1=0 ↔ z=0:=by
  constructor
  · intro hq
    obtain ⟨k,hk⟩:=Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hq)
    have hr:z.re=(k:ℝ)*(2*Real.pi):=by
      have h:=congrArg Complex.im hk
      simpa [Complex.mul_im,Complex.mul_re] using h
    have hk0:k=0:=by
      by_contra hn
      have h1:(1:ℤ)≤|k|:=by have hpos:=abs_pos.mpr hn; omega
      have h1':(1:ℝ)≤|(k:ℝ)|:=by exact_mod_cast h1
      rw [hr,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at hz
      have hπ:0<2*Real.pi:=by positivity
      nlinarith
    rw [hk0,Int.cast_zero,zero_mul] at hk
    exact (mul_eq_zero.mp hk).resolve_left Complex.I_ne_zero
  · intro h
    simp [h]

theorem actualHistAnalyticDivDenominatorNonzero432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (p:HistMomentum)(i:Fin 4)(hp:|(p i).re|<2*Real.pi):
    ((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i)))≠0:=by
  intro h
  by_cases hz:p i=0
  · rcases hε with rfl|rfl <;> simp [hz,Complex.I_ne_zero] at h
  · have hq:Complex.exp ((ε:ℂ)*Complex.I*p i)-1=0:=by
      rw [←actualHistAnalyticDivDenominatorFTC432 ε p i,h,zero_mul]
    rcases hε with rfl|rfl
    · apply hz
      apply (actualHistQComplexCoordinateZero432 (p i) hp).mp
      simpa using hq
    · have hp':|(-(p i)).re|<2*Real.pi:=by simpa using hp
      have hq':Complex.exp (Complex.I*(-p i))-1=0:=by
        simpa only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,mul_neg] using hq
      have hzero:-(p i)=0:=(actualHistQComplexCoordinateZero432 (-(p i)) hp').mp hq'
      exact hz (neg_eq_zero.mp hzero)

/-- Exact literal q*Div subtraction on the admitted complex strip. -/
theorem actualHistAnalyticDivOnStrip432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (f:HistMomentum→ℂ)(p:HistMomentum)(i:Fin 4)(hp:|(p i).re|<2*Real.pi)
    (hd:∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
      (fun z:ℂ=>f (Function.update p i z)) ((t:ℂ)*p i))
    (hc:ContinuousOn (fun t:ℝ=>histMomentumPartial f i (histMomentumLine p i t)) (uIcc 0 1)):
    (Complex.exp ((ε:ℂ)*Complex.I*p i)-1)*histAnalyticDiv ε i f p=
      f p-f (Function.update p i 0):=
  actualHistAnalyticDivContract432 ε f p i hd hc
    (actualHistAnalyticDivDenominatorNonzero432 ε hε p i hp)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAnalyticDivOnStrip432
