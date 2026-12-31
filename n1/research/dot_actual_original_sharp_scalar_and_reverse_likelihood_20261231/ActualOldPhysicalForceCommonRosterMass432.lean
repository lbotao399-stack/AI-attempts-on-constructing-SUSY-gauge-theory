import ActualOldPhysicalForceRosterCard432

/-! Common force raw price summed over the literal genuine
finite physical p+carrier roster. Protected and touched
subrosters separate; lost t^-1 on touched role must use its
original owner/seed price, not a regular estimate.
Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualNativeCollarCompensatedStartup
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]
variable (D:ActualOldStartupFlagGeometry432 (n:=n)){x:Site n}

theorem actualOldPhysicalForceCommonRegularWeightedPrice432
    (β h t C:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)(hC:0≤C)
    (i:ActualOldPhysicalForceLabel432 x)(c:Bool)
    (hGood:¬actualOldStartupTouched432 D.flags (actualOldPhysicalForcePlaquette432 i)):
    h*actualOldPhysicalForceCommonMarkPrice432 D β h t C i c≤
      (β+2*actualCollarSlope)/β+C*t^2/β:=by
  have hz:0≤(β+2*actualCollarSlope)/β:=by positivity [actualCollarSlope_nonnegative]
  have hK:0≤C*t^2/β:=by positivity
  cases c
  · simp only [actualOldPhysicalForceCommonMarkPrice432,hGood,if_false]
    rw [show h*((β+2*actualCollarSlope)/(β*h))=(β+2*actualCollarSlope)/β by
      field_simp [hβ.ne',hh.ne']]
    linarith
  · simp only [actualOldPhysicalForceCommonMarkPrice432,hGood,if_true,if_false]
    rw [show h*(C*t^2/(β*h))=C*t^2/β by field_simp [hβ.ne',hh.ne']]
    linarith

theorem actualOldPhysicalForceCommonTouchedWeightedPrice432
    (β h t C:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (i:ActualOldPhysicalForceLabel432 x)(c:Bool)
    (hBad:actualOldStartupTouched432 D.flags (actualOldPhysicalForcePlaquette432 i)):
    h*actualOldPhysicalForceCommonMarkPrice432 D β h t C i c≤
      2*(β+2*actualCollarSlope)/(β*t)+1/(β*t):=by
  have hz:0≤2*(β+2*actualCollarSlope)/(β*t):=by positivity [actualCollarSlope_nonnegative]
  have hK:0≤1/(β*t):=by positivity
  cases c
  · simp only [actualOldPhysicalForceCommonMarkPrice432,hBad,if_false,if_true]
    rw [show h*(2*(β+2*actualCollarSlope)/(β*h*t))=
      2*(β+2*actualCollarSlope)/(β*t) by field_simp [hβ.ne',hh.ne',ht.ne']]
    linarith
  · simp only [actualOldPhysicalForceCommonMarkPrice432,hBad,if_true]
    rw [show h*(1/(β*h*t))=1/(β*t) by field_simp [hβ.ne',hh.ne',ht.ne']]
    linarith

/-- Exact finite true regular subroster. Taking this positive
sum never claims a touched label globally absent: it belongs
to its original distinct physical owner and separate cost. -/
theorem actualOldPhysicalForceCommonRegularMass432
    (β h t C:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)(hC:0≤C):
    (∑p:{p:ActualOldPhysicalForceLabel432 x×Bool //
      ¬actualOldStartupTouched432 D.flags (actualOldPhysicalForcePlaquette432 p.1)},
      h*actualOldPhysicalForceCommonMarkPrice432 D β h t C p.val.1 p.val.2)≤
      1152*((β+2*actualCollarSlope)/β+C*t^2/β):=by
  classical
  have hCard:Fintype.card {p:ActualOldPhysicalForceLabel432 x×Bool //
      ¬actualOldStartupTouched432 D.flags (actualOldPhysicalForcePlaquette432 p.1)}≤1152:=
    (Fintype.card_subtype_le _).trans (actualOldPhysicalForceRosterCard432 x)
  have hP:0≤(β+2*actualCollarSlope)/β+C*t^2/β:=by positivity [actualCollarSlope_nonnegative]
  calc
    _≤∑p:{p:ActualOldPhysicalForceLabel432 x×Bool //
      ¬actualOldStartupTouched432 D.flags (actualOldPhysicalForcePlaquette432 p.1)},
      (β+2*actualCollarSlope)/β+C*t^2/β:=
      Finset.sum_le_sum fun p _=>actualOldPhysicalForceCommonRegularWeightedPrice432 D
        β h t C hβ hh ht hC p.val.1 p.val.2 p.property
    _≤_:=by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hP

end
end XuGap.ActualMicroscopicRowsU01
