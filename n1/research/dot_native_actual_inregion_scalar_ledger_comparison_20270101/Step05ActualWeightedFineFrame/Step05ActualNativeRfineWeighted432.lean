import Step05ActualNativeRectangularWeightedMatrix432
import Step05ActualNativeFineGaugeAnchor432
import ActualOldNativeParentPathLipschitzRebound432

/-! Actual original fine gauge-gradient incidence on the native
centered parent metric. Each true stored row has two endpoints;
each gauge column has four incoming/four outgoing stored links.
We intentionally allow all three colors in the absolute count;
this fixed before-period overestimate never uses the volume. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
variable (N M:ℕ+)
local instance rfWeightConsumerN:NeZero N.val:=⟨N.ne_zero⟩
local instance rfWeightConsumerM:NeZero M.val:=⟨M.ne_zero⟩
local instance rfWeightConsumerMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem rawTopNativeRfineWeightedEntry432(L:ℕ)(hNM:N.val=L*M.val)(ρ:ℝ)(hρ:0≤ρ)
    (e:RawTopOriginalFineSlot432 N)(q:RawTopOriginalGaugeSite432 N):
    rawTopNativeRectWeight432 (rawTopNativeFineSlotAnchor432 N M L) (rawTopNativeFineGaugeAnchor432 N M L) ρ
      (rawTopOriginalRfine432 N) e q≤Real.exp ρ *
      ((if e.1.1=q.1 then (1:ℝ) else 0)+(if advance e.1.1 e.1.2=q.1 then 1 else 0)):=by
  let a:=rawTopNativeFineSlotAnchor432 N M L
  let b:=rawTopNativeFineGaugeAnchor432 N M L
  have hd1(h:e.1.1=q.1):dist (a e) (b q)≤1:=by
    unfold a b rawTopNativeFineSlotAnchor432 rawTopNativeFineGaugeAnchor432
    rw [h,dist_self];norm_num
  have hd2(h:advance e.1.1 e.1.2=q.1):dist (a e) (b q)≤1:=by
    unfold a b rawTopNativeFineSlotAnchor432 rawTopNativeFineGaugeAnchor432
    rw [←h]
    exact actualOldNativeParentAdvanceDist432 L hNM e.1.1 e.1.2
  have hExp(h:dist (a e) (b q)≤1):Real.exp (ρ*dist (a e) (b q))≤Real.exp ρ:=by
    apply Real.exp_le_exp.mpr
    simpa using mul_le_mul_of_nonneg_left h hρ
  unfold rawTopNativeRectWeight432 rawTopOriginalRfine432
  change Real.exp (ρ*dist (a e) (b q))*_≤_
  by_cases h1:e.1.1=q.1 <;> by_cases h2:advance e.1.1 e.1.2=q.1 <;> by_cases hc:e.2=q.2
  all_goals simp (disch:=assumption) only [if_pos,if_neg,sub_self,sub_zero,zero_sub,abs_zero,abs_one,abs_neg,mul_zero,mul_one,zero_add,add_zero]
  all_goals first | exact hExp (hd1 h1) | exact hExp (hd2 h2) | positivity | norm_num

theorem rawTopNativeSiteSelectorSum432(y:Site N.val):
    (∑x:Site N.val,if x=y then (1:ℝ) else 0)=1:=by
  classical
  rw [Finset.sum_eq_single y]
  · simp
  · intro j _ hj;simp [hj]
  · simp

theorem rawTopNativeRfineWeightedRowsCols432(L:ℕ)(hNM:N.val=L*M.val)(ρ:ℝ)(hρ:0≤ρ):
    (∀e:RawTopOriginalFineSlot432 N,∑q:RawTopOriginalGaugeSite432 N,
      rawTopNativeRectWeight432 (rawTopNativeFineSlotAnchor432 N M L) (rawTopNativeFineGaugeAnchor432 N M L) ρ
        (rawTopOriginalRfine432 N) e q≤6*Real.exp ρ) ∧
    (∀q:RawTopOriginalGaugeSite432 N,∑e:RawTopOriginalFineSlot432 N,
      rawTopNativeRectWeight432 (rawTopNativeFineSlotAnchor432 N M L) (rawTopNativeFineGaugeAnchor432 N M L) ρ
        (rawTopOriginalRfine432 N) e q≤24*Real.exp ρ):=by
  classical
  constructor
  · intro e
    refine (Finset.sum_le_sum (fun q _=>rawTopNativeRfineWeightedEntry432 N M L hNM ρ hρ e q)).trans ?_
    rw [←Finset.mul_sum,Finset.sum_add_distrib]
    have hCount(y:Site N.val):(∑q:RawTopOriginalGaugeSite432 N,if q.1=y then (1:ℝ) else 0)=3:=by
      change (∑q:Site N.val×Fin 3,if q.1=y then (1:ℝ) else 0)=3
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp only [rawTopNativeSiteSelectorSum432,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
      norm_num
    rw [show (∑q:RawTopOriginalGaugeSite432 N,if e.1.1=q.1 then (1:ℝ) else 0)=3 by simpa [eq_comm] using hCount e.1.1,
      show (∑q:RawTopOriginalGaugeSite432 N,if advance e.1.1 e.1.2=q.1 then (1:ℝ) else 0)=3 by simpa [eq_comm] using hCount (advance e.1.1 e.1.2)]
    ring_nf
    rfl
  · intro q
    refine (Finset.sum_le_sum (fun e _=>rawTopNativeRfineWeightedEntry432 N M L hNM ρ hρ e q)).trans ?_
    rw [←Finset.mul_sum,Finset.sum_add_distrib]
    have hRet(x:Site N.val)(j:Fin 4):advance x j=q.1↔x=retreat q.1 j:=by
      constructor
      · intro h
        rw [←h,retreat_advance]
      · intro h
        rw [h,advance_retreat]
    have h1:(∑e:RawTopOriginalFineSlot432 N,if e.1.1=q.1 then (1:ℝ) else 0)=12:=by
      change (∑e:(Site N.val×Fin 4)×Fin 3,if e.1.1=q.1 then (1:ℝ) else 0)=12
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      have H:(∑e:Site N.val×Fin 4,if e.1=q.1 then (1:ℝ) else 0)=4:=by
        rw [Fintype.sum_prod_type,Finset.sum_comm]
        simp only [rawTopNativeSiteSelectorSum432,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
        norm_num
      rw [show (∑c:Fin 3,∑e:Site N.val×Fin 4,if e.1=q.1 then (1:ℝ) else 0)=∑c:Fin 3,(4:ℝ)
        from Finset.sum_congr rfl (fun _ _=>H)]
      norm_num
    have h2:(∑e:RawTopOriginalFineSlot432 N,if advance e.1.1 e.1.2=q.1 then (1:ℝ) else 0)=12:=by
      change (∑e:(Site N.val×Fin 4)×Fin 3,if advance e.1.1 e.1.2=q.1 then (1:ℝ) else 0)=12
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      have H:(∑e:Site N.val×Fin 4,if advance e.1 e.2=q.1 then (1:ℝ) else 0)=4:=by
        rw [Fintype.sum_prod_type,Finset.sum_comm]
        simp_rw [hRet,rawTopNativeSiteSelectorSum432]
        norm_num
      rw [show (∑c:Fin 3,∑e:Site N.val×Fin 4,if advance e.1 e.2=q.1 then (1:ℝ) else 0)=∑c:Fin 3,(4:ℝ)
        from Finset.sum_congr rfl (fun _ _=>H)]
      norm_num
    rw [h1,h2]
    linarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRfineWeightedRowsCols432
