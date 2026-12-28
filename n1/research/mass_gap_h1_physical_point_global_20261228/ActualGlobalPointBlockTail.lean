import XuGap.ActualGlobalPointBlockData
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
theorem actualFixedInput_row_decay (d j k:ℕ) {C:ℝ} (hC:0≤C) :
    C*(1+((2*j:ℕ):ℝ)+((2*k:ℕ):ℝ))^d/(1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^(d+2)≤
      (2^d*C*(1+((2*k:ℕ):ℝ))^(d+2))/(1+(j:ℝ))^2 := by
  refine (actualBlock_weighted_decay d (2*j) (2*k) hC).trans ?_
  have hj : 1+(j:ℝ)≤(1+((2*k:ℕ):ℝ))*(1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k,
      le_abs_self (2*(j:ℝ)-2*(k:ℝ)),abs_nonneg (2*(j:ℝ)-2*(k:ℝ)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg (2*(j:ℝ)-2*(k:ℝ)))]
  have hpow := pow_le_pow_left₀ (by positivity :0≤1+(j:ℝ)) hj 2
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ (2^d*C*(1+((2*k:ℕ):ℝ))^d)*(1/(1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^2)*
          ((1+((2*k:ℕ):ℝ))*(1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|))^2 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [pow_add,mul_pow];field_simp;ring

variable (e:ℕ→ℝ) (he:∀ n,0<e n) (a:ℕ→ℂ) (i:ι) (f:SpaceTest)
variable (d:ℕ) {C:ℝ} (hC:0≤C)
variable (h:∀ n j k:ℕ,‖a n • physicalPoint (X.fields.form i) (e n*(2+(j:ℝ)+k)) 0‖≤C*(1+(j:ℝ)+k)^d)
include he hC h in
theorem actualGlobalPointBlock_fixedInput_row (m:ℕ) :
    ∃ B:ℝ,0≤B ∧ ∀ l n j:ℕ,2*(j+1)≤l→
      ‖actualEvenWindow S (e n) j*actualGlobalPointBlock X e a i f l m n‖≤B/(1+(j:ℝ))^2 := by
  let K:=9^(d+2)*weightIntegral (volume:Measure Momentum)*blockTest volume (axis 0) (d+2) f*C
  have hTest:0≤blockTest volume (axis 0) (d+2) f:=by
    unfold blockTest; exact add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hW:=weightIntegral_nonneg (volume:Measure Momentum)
  have hK:0≤K:=by unfold K;positivity
  let B:=2^d*K*(∑ k∈Finset.range (m+1),(1+((2*k:ℕ):ℝ))^(d+2))
  refine ⟨B,by unfold B;positivity,fun l n j hj=>?_⟩
  let W (k:ℕ):=actualEvenWindow S (e n) k
  let D:=actualGlobalPointBlock X e a i f l (2*(m+1)) n
  let P:=S.cut (e n*m)
  have hR : D*P=actualGlobalPointBlock X e a i f l m n :=
    actualGlobalPointBlock_rightNest X e he a i f l (by omega) n
  have hD : D*S.cut (e n*(2*((m:ℝ)+1)))=D := by
    rw [show e n*(2*((m:ℝ)+1))=e n*((2*(m+1):ℕ):ℝ) by push_cast;ring]
    exact actualGlobalPointBlock_rightNest X e he a i f l (m:=2*(m+1)) (k:=2*(m+1)) le_rfl n
  have hEq : W j*actualGlobalPointBlock X e a i f l m n=
      (∑ k∈Finset.range (m+1),W j*D*W k)*P := by
    rw [← Finset.mul_sum,show ∑ k∈Finset.range (m+1),W k=S.cut (e n*(2*((m:ℝ)+1))) from
        actualEvenWindow_sum S (e n) (he n).le m,
        mul_assoc (W j),hD,mul_assoc,hR]
  change ‖W j*actualGlobalPointBlock X e a i f l m n‖≤_
  rw [hEq]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (S.cut_band _).contraction).trans ?_)
  refine (norm_sum_le _ _).trans ?_
  have hTerm (k:ℕ) (hk:k∈Finset.range (m+1)) :
      ‖W j*D*W k‖≤(2^d*K*(1+((2*k:ℕ):ℝ))^(d+2))/(1+(j:ℝ))^2 :=
    (actualGlobalPointBlock_evenRow X e he a i f d hC h (d+2) l (2*(m+1)) n j k hj
      (by have:=Finset.mem_range.mp hk;omega)).trans (actualFixedInput_row_decay d j k hK)
  refine (Finset.sum_le_sum fun k hk=>hTerm k hk).trans_eq ?_
  unfold B
  rw [← Finset.sum_div,← Finset.mul_sum]

include he hC h in
theorem actualGlobalPointBlock_tail (m:ℕ) (δ:ℝ) (hδ:0<δ) :
    ∃ N:ℕ,∀ l k:ℕ,N≤l→N≤k→∀ n,‖actualGlobalPointBlock X e a i f l m n-
      actualGlobalPointBlock X e a i f k m n‖≤δ := by
  obtain ⟨B,hB,hRow⟩:=actualGlobalPointBlock_fixedInput_row X e he a i f d hC h m
  let w (j:ℕ):ℝ:=1/(1+(j:ℝ))^2
  have hw (j:ℕ):0≤w j:=by unfold w;positivity
  have hs:Summable w:=by
    have g:=((Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num)).comp_injective
      (show Function.Injective (fun n:ℕ=>n+1) from fun a b h=>by change a+1=b+1 at h;omega)
    convert g using 1
    funext n
    simp [w,add_comm]
  have hCauchy := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq
  have hϵ:0<δ/(2*B+1):=by positivity
  obtain ⟨J,hJ⟩:=hCauchy (δ/(2*B+1)) hϵ
  refine ⟨2*(J+1),fun l k hl hk n=>?_⟩
  let R:=max (max l k) J
  let D:=actualGlobalPointBlock X e a i f (2*(R+1)) m n
  let W (j:ℕ):=actualEvenWindow S (e n) j
  let P:=S.cut (e n*l)
  let Q:=S.cut (e n*k)
  have hR1:l≤2*(R+1):=by unfold R;omega
  have hR2:k≤2*(R+1):=by unfold R;omega
  have hL:P*D=actualGlobalPointBlock X e a i f l m n:=actualGlobalPointBlock_leftNest X e he a i f hR1 m n
  have hK:Q*D=actualGlobalPointBlock X e a i f k m n:=actualGlobalPointBlock_leftNest X e he a i f hR2 m n
  have hsum : (∑ j∈Finset.range (R+1), W j*D)=D := by
    rw [← Finset.sum_mul,show ∑ j∈Finset.range (R+1),W j=S.cut (e n*(2*((R:ℝ)+1))) from actualEvenWindow_sum S (e n) (he n).le R]
    rw [show e n*(2*((R:ℝ)+1))=e n*((2*(R+1):ℕ):ℝ) by push_cast;ring]
    exact actualGlobalPointBlock_leftNest X e he a i f (l:=2*(R+1)) (k:=2*(R+1)) le_rfl m n
  rw [← hL,← hK,← hsum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hTerm (j:ℕ) (hj:j∈Finset.range (R+1)) :
      ‖P*(W j*D)-Q*(W j*D)‖≤(if J≤j then 2*B*w j else 0) := by
    by_cases hjJ:J≤j
    · rw [if_pos hjJ]
      have hRow' := hRow (2*(R+1)) n j (by have:=Finset.mem_range.mp hj;omega)
      calc
        _ ≤ ‖P*(W j*D)‖+‖Q*(W j*D)‖:=norm_sub_le _ _
        _ ≤ ‖W j*D‖+‖W j*D‖:=add_le_add
          ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (S.cut_band _).contraction))
          ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (S.cut_band _).contraction))
        _ ≤ _ := by unfold w; linarith only [hRow',show 2*B*(1/(1+(j:ℝ))^2)=2*(B/(1+(j:ℝ))^2) by ring]
    · rw [if_neg hjJ]
      have hPl : P*W j=W j := by
        unfold P W actualEvenWindow
        apply actualEnergyWindow_inside S (e n) (e n*l) (he n).le
        apply mul_le_mul_of_nonneg_left _ (he n).le
        exact_mod_cast (show 2*j+2≤l by omega)
      have hQl : Q*W j=W j := by
        unfold Q W actualEvenWindow
        apply actualEnergyWindow_inside S (e n) (e n*k) (he n).le
        apply mul_le_mul_of_nonneg_left _ (he n).le
        exact_mod_cast (show 2*j+2≤k by omega)
      rw [← mul_assoc,← mul_assoc,hPl,hQl,sub_self,norm_zero]
  refine (Finset.sum_le_sum fun j hj=>hTerm j hj).trans ?_
  rw [← Finset.sum_filter]
  have hsA : (Finset.range (R+1)).filter (fun j=>J≤j)=Finset.Ico J (R+1) := by
    ext j
    simp [and_comm]
  rw [hsA,← Finset.mul_sum,Finset.sum_Ico_eq_sub w (by unfold R;omega)]
  have hsmall:=hJ (R+1) (by unfold R;omega) J le_rfl
  rw [Real.dist_eq] at hsmall
  have hss:= (le_abs_self _).trans (le_of_lt hsmall)
  refine (mul_le_mul_of_nonneg_left hss (by positivity)).trans ?_
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity :0<2*B+1)).2 (by nlinarith only [hB,hδ])

#print axioms XuGap.ActualUltraPreHilbert.actualFixedInput_row_decay
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointBlock_fixedInput_row
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointBlock_tail
end ActualUltraPreHilbert
end XuGap
