import ActualOldNativeCpreScheduleCore432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
/-- A single stage value at current order K, regardless of the previous
admitted order K or K+1. No step width enters its choice. -/
def actualOldNativeC3StageSigma432 (K:ℕ)(κmin D:ℝ):ℝ:=
  max 0 (max (actualOldNativeC3Z0Cost432 K K κmin D)
    (actualOldNativeC3Z0Cost432 (K+1) K κmin D))+2

theorem actualOldNativeC3StageSigmaPositive432 (K:ℕ)(κmin D:ℝ):
    0<actualOldNativeC3StageSigma432 K κmin D:=by
  unfold actualOldNativeC3StageSigma432
  linarith [le_max_left (0:ℝ) (max (actualOldNativeC3Z0Cost432 K K κmin D)
    (actualOldNativeC3Z0Cost432 (K+1) K κmin D))]

theorem actualOldNativeC3StageSigmaDestBudget432 (J K:ℕ)(κmin D:ℝ)
    (hJK:K≤J)(hKJ:J≤K+1):
    actualOldNativeC3Z0Cost432 J K κmin D+2≤actualOldNativeC3StageSigma432 K κmin D:=by
  unfold actualOldNativeC3StageSigma432
  have h:J=K∨J=K+1:=by omega
  rcases h with h|h
  · subst J
    have h1:=le_max_left (actualOldNativeC3Z0Cost432 K K κmin D) (actualOldNativeC3Z0Cost432 (K+1) K κmin D)
    have h2:=le_max_right (0:ℝ) (max (actualOldNativeC3Z0Cost432 K K κmin D) (actualOldNativeC3Z0Cost432 (K+1) K κmin D))
    linarith
  · subst J
    have h1:=le_max_right (actualOldNativeC3Z0Cost432 K K κmin D) (actualOldNativeC3Z0Cost432 (K+1) K κmin D)
    have h2:=le_max_right (0:ℝ) (max (actualOldNativeC3Z0Cost432 K K κmin D) (actualOldNativeC3Z0Cost432 (K+1) K κmin D))
    linarith

/-- Width uses only current and next numerical orders and universal kappa
lower, from the empty-history positivity receipt. -/
def actualOldNativeC3FineCost432 (J K:ℕ)(κmin:ℝ):ℝ:=
  actualOldFineComplementRelativeGramConst432 J K κmin
    (actualOldNativeTUniformWidth432 J K κmin)

/-- Max over the next admitted choices K=J and K=J−1, decided before L.
The stage sigma multiplies both prices before taking the block threshold. -/
def actualOldNativeC3BlockSquareThreshold432 (J:ℕ)(κmin D:ℝ):ℝ:=
  actualOldNativeC3StageSigma432 J κmin D*
    max (actualOldNativeC3FineCost432 J J κmin)
        (actualOldNativeC3FineCost432 J (J-1) κmin)

theorem actualOldNativeC3BlockSquareThresholdNonneg432 (J:ℕ)(κmin D:ℝ):
    0≤actualOldNativeC3BlockSquareThreshold432 J κmin D:=by
  have hσ:0≤actualOldNativeC3StageSigma432 J κmin D:=
    (actualOldNativeC3StageSigmaPositive432 J κmin D).le
  have hF (K:ℕ):0≤actualOldNativeC3FineCost432 J K κmin:=by
    unfold actualOldNativeC3FineCost432 actualOldFineComplementRelativeGramConst432 actualOldFineComplementRelativeConst432
    positivity
  exact mul_nonneg hσ ((hF J).trans (le_max_left _ _))

theorem actualOldNativeC3BlockBudget432 (J K L:ℕ)(κmin D:ℝ)
    (hJK:K≤J)(hKJ:J≤K+1)(hL:0<L)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(L:ℝ)^2):
    actualOldNativeC3StageSigma432 J κmin D*
      (actualOldFineComplementRelativeGramConst432 J K κmin
        (actualOldNativeTUniformWidth432 J K κmin)/(L:ℝ)^2)≤1:=by
  have hσ:0≤actualOldNativeC3StageSigma432 J κmin D:=
    (actualOldNativeC3StageSigmaPositive432 J κmin D).le
  have hLp:0<(L:ℝ):=by exact_mod_cast hL
  have hk:K=J∨K=J-1:=by omega
  have hcost:actualOldNativeC3FineCost432 J K κmin≤max
      (actualOldNativeC3FineCost432 J J κmin) (actualOldNativeC3FineCost432 J (J-1) κmin):=by
    rcases hk with h|h
    · rw [h];exact le_max_left _ _
    · rw [h];exact le_max_right _ _
  have h:=mul_le_mul_of_nonneg_left hcost hσ
  change actualOldNativeC3StageSigma432 J κmin D*actualOldNativeC3FineCost432 J K κmin≤
    actualOldNativeC3BlockSquareThreshold432 J κmin D at h
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (sq_pos_of_pos hLp)).mpr
  simpa [actualOldNativeC3FineCost432] using h.trans hBlock

theorem actualOldNativeC3BlockOddExists432 (J:ℕ)(κmin D:ℝ)(L0:ℕ):
    ∃L:ℕ,L%2=1∧3≤L∧L0≤L∧
      actualOldNativeC3BlockSquareThreshold432 J κmin D≤(L:ℝ)^2:=by
  obtain ⟨n,hn⟩:=exists_nat_ge (Real.sqrt (actualOldNativeC3BlockSquareThreshold432 J κmin D))
  refine ⟨2*(n+L0+1)+1,by omega,by omega,by omega,?_⟩
  have hN:(n:ℝ)≤((2*(n+L0+1)+1:ℕ):ℝ):=by exact_mod_cast (show n≤2*(n+L0+1)+1 by omega)
  have hh:=pow_le_pow_left₀ (Real.sqrt_nonneg _) (hn.trans hN) 2
  rw [Real.sq_sqrt (actualOldNativeC3BlockSquareThresholdNonneg432 J κmin D)] at hh
  exact hh
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3StageSigmaDestBudget432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3BlockBudget432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3BlockOddExists432
