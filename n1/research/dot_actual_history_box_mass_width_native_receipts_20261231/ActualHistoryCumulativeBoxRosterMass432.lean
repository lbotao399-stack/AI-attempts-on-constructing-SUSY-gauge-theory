import ActualHistoryCumulativeBoxRoster432

/-! Actual prefix-width/total-width sum under physical L≥3 and
one J decrement per step. This pays probability-sum exponential
factors and principal sinc logarithms without a depth count. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def actualHistBoxRosterWidthSum432 (r:ActualHistBoxRoster432):ℝ:=
  (r.extra.map (fun n=>(n:ℝ))).sum

def actualHistBoxRosterRatioMass432 (r:ActualHistBoxRoster432):ℝ:=
  actualHistBoxRosterWidthSum432 r/(r.width:ℝ)

theorem actualHistBoxRosterAppendWidthSum432
    (r:ActualHistBoxRoster432)(s:ActualOrdinaryHistoryStep):
    actualHistBoxRosterWidthSum432 (actualHistBoxRosterAppend432 r s)≤
      actualHistBoxRosterWidthSum432 r+(r.width:ℝ):=by
  by_cases h:r.J=s.J
  · simp [actualHistBoxRosterWidthSum432,actualHistBoxRosterAppend432,h]
  · simp [actualHistBoxRosterWidthSum432,actualHistBoxRosterAppend432,h,List.sum_append]

theorem actualHistBoxRosterAppendMassCap432
    (r:ActualHistBoxRoster432)(s:ActualOrdinaryHistoryStep)
    (hR:0<r.width)(hL:3≤s.L)(hM:actualHistBoxRosterRatioMass432 r≤1):
    actualHistBoxRosterRatioMass432 (actualHistBoxRosterAppend432 r s)≤1:=by
  have hr:0<(r.width:ℝ):=by exact_mod_cast hR
  have hl:(3:ℝ)≤s.L:=by exact_mod_cast hL
  have hnum:actualHistBoxRosterWidthSum432 r≤r.width:=by
    have h:actualHistBoxRosterWidthSum432 r≤1*(r.width:ℝ):=
      (div_le_iff₀ hr).mp hM
    simpa using h
  have hpos:0<((actualHistBoxRosterAppend432 r s).width:ℝ):=by
    simp [actualHistBoxRosterAppend432,Nat.cast_mul]
    positivity
  unfold actualHistBoxRosterRatioMass432
  apply (div_le_iff₀ hpos).mpr
  simp only [one_mul,actualHistBoxRosterAppend432,Nat.cast_mul]
  calc
    _≤actualHistBoxRosterWidthSum432 r+(r.width:ℝ):=
      actualHistBoxRosterAppendWidthSum432 r s
    _≤2*(r.width:ℝ):=by linarith
    _≤(s.L:ℝ)*(r.width:ℝ):=mul_le_mul_of_nonneg_right (by linarith) hr.le

theorem actualHistBoxRosterFoldMassCap432
    (steps:List ActualOrdinaryHistoryStep)(r:ActualHistBoxRoster432)
    (hR:0<r.width)(hM:actualHistBoxRosterRatioMass432 r≤1)
    (hL:∀s∈steps,3≤s.L):
    actualHistBoxRosterRatioMass432 (steps.foldl actualHistBoxRosterAppend432 r)≤1:=by
  induction steps generalizing r with
  | nil=>exact hM
  | cons s steps ih=>
    apply ih
    · exact Nat.mul_pos s.hL hR
    · exact actualHistBoxRosterAppendMassCap432 r s hR (hL s (by simp)) hM
    · intro t ht; exact hL t (by simp [ht])

theorem actualHistBoxRosterCumulativeMassCap432
    (s:ActualOrdinaryHistoryStep)(steps:List ActualOrdinaryHistoryStep)
    (hL:∀t∈steps,3≤t.L):
    actualHistBoxRosterRatioMass432
      (steps.foldl actualHistBoxRosterAppend432 (actualHistBoxRosterInitial432 s))≤1:=by
  apply actualHistBoxRosterFoldMassCap432
  · exact s.hL
  · simp [actualHistBoxRosterRatioMass432,actualHistBoxRosterWidthSum432,
      actualHistBoxRosterInitial432]
  · exact hL

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistBoxRosterCumulativeMassCap432
