import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Original MovingObserver Tilt (3)-(4): true complete named
face/X coefficient recurrence with one positive global mass hit F=mP.
The actual step ratio L>=2 and geometric source factor L^-2
produce a rapid L^-r marked tail, including emitted scalars once.
One ordinary vacuum scalar G>=1/2 after common extraction. -/
namespace XuGap.ActualMovingTiltGrade851
open scoped BigOperators
noncomputable section

theorem actualPositiveMassTail (w:ℕ→ℝ)(L F:ℝ)(hL:2≤L)(hF:0≤F)
    (h0:w 0≤F)(hrec:∀ r,w (r+1)≤w r/(2*L^2)+F/L^r):
    ∀ r,w r≤2*L*F/L^r:=by
  have hLp:0<L:=by linarith
  intro r
  induction r with
  | zero =>
    simp only [pow_zero,div_one]
    nlinarith only [h0,hF,mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*L by linarith) hF]
  | succ r ih =>
    calc
      _≤w r/(2*L^2)+F/L^r:=hrec r
      _≤(2*L*F/L^r)/(2*L^2)+F/L^r:=
        add_le_add (div_le_div_of_nonneg_right ih (show 0≤2*L^2 by positivity)) le_rfl
      _≤_:=by
        rw [show L^(r+1)=L^r*L from pow_succ L r]
        apply (le_div_iff₀ (by positivity : 0<L^r*L)).2
        have hh:((2*L*F/L^r)/(2*L^2)+F/L^r)*(L^r*L)=F+L*F:=by field_simp
        rw [hh]
        nlinarith only [hF,mul_le_mul_of_nonneg_right (show (1:ℝ)≤L by linarith) hF]

theorem actualEmittedMassSum (w e:ℕ→ℝ)(L F:ℝ)(hL:2≤L)(hF:0≤F)
    (h0:w 0≤F)(hrec:∀ r,w (r+1)≤w r/(2*L^2)+F/L^r)
    (hEmitted:∀ r,|e r|≤w r)(N:ℕ):
    ∑ r∈Finset.range N,|e r|≤4*L*F:=by
  have hLp:0<L:=by linarith
  have hq:0≤L⁻¹:=inv_nonneg.mpr hLp.le
  have hql:L⁻¹≤(1/2:ℝ):=by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hLp).2
    linarith
  have htail:=actualPositiveMassTail w L F hL hF h0 hrec
  calc
    _≤∑ r∈Finset.range N,2*L*F*(1/2:ℝ)^r:=by
      apply Finset.sum_le_sum
      intro r _
      refine (hEmitted r).trans ((htail r).trans ?_)
      rw [div_eq_mul_inv,←inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hql r) (by positivity)
    _=(2*L*F)*(∑ r∈Finset.range N,(1/2:ℝ)^r):=by rw [Finset.mul_sum]
    _≤(2*L*F)*2:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hs:∀ n:ℕ,(∑ r∈Finset.range n,(1/2:ℝ)^r)=2-2*(1/2:ℝ)^n:=by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
      rw [hs]
      linarith only [show 0≤2*(1/2:ℝ)^N by positivity]
    _=_:=by ring

/-- The same complete normalized local line reading after pure
mass scalar extraction. m times its actual tilted inverse moment
has one positive mass strike; G is the unmarked ordinary sea divisor. -/
theorem actualTiltMomentFromGrade (w e:ℕ→ℝ)(L m P G term moment:ℝ)(N:ℕ)
    (hL:2≤L)(hm:0<m)(hP:0≤P)(hG:(1/2:ℝ)≤G)
    (h0:w 0≤m*P)(hrec:∀ r,w (r+1)≤w r/(2*L^2)+(m*P)/L^r)
    (hEmitted:∀ r,|e r|≤w r)(hTerm:|term|≤m*P)
    (hActual:m*moment≤((∑ r∈Finset.range N,|e r|)+|term|)/G):
    moment≤2*(4*L+1)*P:=by
  have hsum:=actualEmittedMassSum w e L (m*P) hL (by positivity) h0 hrec hEmitted N
  have hb:((∑ r∈Finset.range N,|e r|)+|term|)≤(4*L+1)*(m*P):=by
    linarith only [hsum,hTerm]
  have hGp:0<G:=by linarith
  have h:=hActual.trans (div_le_div_of_nonneg_right hb hGp.le)
  have h2:((4*L+1)*(m*P))/G≤2*((4*L+1)*(m*P)):=by
    apply (div_le_iff₀ hGp).2
    nlinarith only [hG,show 0≤(4*L+1)*(m*P) by positivity]
  have hh:=h.trans h2
  apply (le_of_mul_le_mul_left _ hm)
  convert hh using 1
  ring
end
end XuGap.ActualMovingTiltGrade851
#print axioms XuGap.ActualMovingTiltGrade851.actualPositiveMassTail
#print axioms XuGap.ActualMovingTiltGrade851.actualEmittedMassSum
#print axioms XuGap.ActualMovingTiltGrade851.actualTiltMomentFromGrade
