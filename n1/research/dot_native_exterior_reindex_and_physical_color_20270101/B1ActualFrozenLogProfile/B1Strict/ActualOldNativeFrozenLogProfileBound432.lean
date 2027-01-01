import ActualOldNativeAllChannelFrozenProfile432
/-! Actual original frozen logarithm profile is small on its own
support, even when its compact argument is arbitrary. No raw
unprofiled log bound or false global log chart required. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
theorem actualOldNativeFrozenLogProfileBound432(u:SU2)(dchart cfrozen t:ℝ)(χ:ℝ→ℝ)
    (hs:0<cfrozen*t)(hχ:∀x,0≤χ x∧χ x≤1)(hSupport:∀x,χ x≠0→x≤2)(c:Fin 3):
    |actualOldNativeFrozenLogProfile432 u dchart cfrozen t χ c|≤2*(cfrozen*t):=by
  unfold actualOldNativeFrozenLogProfile432
  split_ifs with hb
  · let a:=actualOldNativeFrozenSmallLog432 u
    let x:=(∑d:Fin 3,(a d)^2)/(cfrozen*t)^2
    change |a c*χ x|≤_
    by_cases h:χ x=0
    · simp [h,hs.le]
    · have hx:x≤2:=hSupport x h
      have hsq:0<(cfrozen*t)^2:=by positivity
      have hsum:∑d:Fin 3,(a d)^2≤2*(cfrozen*t)^2:=(div_le_iff₀ hsq).mp hx
      have hc:(a c)^2≤∑d:Fin 3,(a d)^2:=Finset.single_le_sum (fun i _=>sq_nonneg (a i)) (Finset.mem_univ c)
      have ha:|a c|≤2*(cfrozen*t):=by
        apply (sq_le_sq₀ (abs_nonneg _) (show 0≤2*(cfrozen*t) by positivity)).mp
        rw [sq_abs]
        exact (hc.trans hsum).trans (by nlinarith [sq_nonneg (cfrozen*t)])
      rw [abs_mul,abs_of_nonneg (hχ x).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hχ x).2).trans ha
  · simpa using (mul_nonneg (by norm_num:0≤(2:ℝ)) hs.le)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrozenLogProfileBound432
