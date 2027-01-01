import ActualPaperWilsonStartupMixedLight432
import ActualPaperWilsonStartupNativeCore432
import ActualOldRootedFaceScalarAggregation432
import ActualOldRootedFaceIncidence432
namespace Paper
open YM YM.CF YM.Wilson YM.WilsonStartup YM.Lattice YM.RG YM.Ac YM.Next.Foundations
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {n:Side}
abbrev ActualNativeStartupHub432(n:Side):=ActualOldRootedFaceScalarAggregation.Hub (X:=Site n)
def actualPaperNativeResidualCoeff432(c:Clip)(β:ℝ)(p:Cell n):ℝ:=
    -(β*Design.bulk c)/(touched p).card
def actualPaperNativeRootedScalar432(c:Clip)(β:ℝ)(X:ActualNativeStartupHub432 n)(U:Config SU.group n):ℝ:=
    ∑p:Cell n,if touched p=X.val.2 then actualPaperNativeResidualCoeff432 c β p * residual SU.group p U else 0
/-- Same pure-Wilson correction on the exact full native rooted support map. -/
theorem actualPaperNativeRootedScalarTotal432(c:Clip)(β:ℝ)(U:Config SU.group n):
    (∑X:ActualNativeStartupHub432 n,actualPaperNativeRootedScalar432 c β X U)=
      ∑p:Cell n,-(β*Design.bulk c)*residual SU.group p U:=by
  unfold actualPaperNativeRootedScalar432
  calc
    _=∑X:ActualNativeStartupHub432 n,∑p:Cell n,
      if X.val.2=touched p then (-(β*Design.bulk c)*residual SU.group p U)/(touched p).card else 0:=by
      apply Finset.sum_congr rfl;intro X _
      apply Finset.sum_congr rfl;intro p _
      by_cases h:X.val.2=touched p <;> simp [h,eq_comm,actualPaperNativeResidualCoeff432,div_mul_eq_mul_div]
    _=_:=ActualOldRootedFaceScalarAggregation.aggregate touched
      (fun p=>⟨p.1,anchor_visit p⟩) (fun p=>-(β*Design.bulk c)*residual SU.group p U)
/-- Each root's full actual face support lies in its original 2B pad. -/
theorem actualPaperNativeRootedFacePad432(b:BudgetPoint)(hB:2≤b.B)(p:Cell n)(o:Site n)
    (ho:o∈touched p): touched p⊆pad b o:=by
  intro z hz
  apply (mem_pad ..).mpr
  have h:=separation_triangle o p.1 z
  have h₁:=visit_near p ho
  have h₂:=visit_near p hz
  rw [separation_comm p.1 z] at h
  omega
/-- Cover price uses actual support cardinal geometry, independent of period. -/
theorem actualPaperNativeRootedFaceCover432(b:BudgetPoint)(hB:2≤b.B)(p:Cell n)(o:Site n)
    (ho:o∈touched p):coverNumber b.B (touched p)≤5^4:=
  (Corona.cover_mono (actualPaperNativeRootedFacePad432 b hB p o ho) b.B).trans (Start.pad_cost (b:=b) o)
/-- Actual torus face incidence, four corners per independent orientation. -/
theorem actualPaperNativeRootedFaceCount432(o:Site n):
    Fintype.card {p:Cell n//o∈touched p}≤4*Fintype.card PlaqAxes:=by
  let off:PlaqAxes→Fin 4→Site n:=fun a=>![0,step a.val.1,step a.val.1+step a.val.2,step a.val.2]
  apply ActualOldRootedFaceIncidence.four_corner_cap off touched _ o
  intro p x
  rw [four_visit p]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl|h|rfl)
    · exact ⟨0,by simp [off]⟩
    · exact ⟨1,by simp [off]⟩
    · refine ⟨2,?_⟩;simp [off,←add_assoc,h]
    · exact ⟨3,by simp [off]⟩
  · rintro ⟨i,hi⟩
    fin_cases i <;> simp [off,←add_assoc] at hi <;> tauto
/-- Actual root support cost per face, no dependence on the period. -/
theorem actualPaperNativeRootedCoeffNorm432(c:Clip)(hc:c.direct≤1)(β:ℝ)(p:Cell n):
    ‖actualPaperNativeResidualCoeff432 c β p‖≤‖β‖:=by
  have hcard:1≤(touched p).card:=Finset.one_le_card.mpr ⟨p.1,anchor_visit p⟩
  have he:1≤((touched p).card:ℝ):=by exact_mod_cast hcard
  have hbulk:0≤Design.bulk c:=sub_nonneg.mpr hc
  have hb:Design.bulk c≤1:=sub_le_self _ c.quadratic_pos.le
  unfold actualPaperNativeResidualCoeff432
  rw [norm_div,norm_neg,norm_mul,Real.norm_of_nonneg hbulk,Real.norm_of_nonneg (by positivity : 0≤((touched p).card:ℝ))]
  exact (div_le_self (mul_nonneg (norm_nonneg _) hbulk) he).trans
    (mul_le_of_le_one_right (norm_nonneg _) hb)
def actualPaperNativeRootedPrice432(b:BudgetPoint)(c:Clip)(β C:ℝ)(X:ActualNativeStartupHub432 n):ℝ:=
    ∑p:Cell n,if touched p=X.val.2 then ‖actualPaperNativeResidualCoeff432 c β p‖*C*b.threshold^5 else 0
/-- Exact 4×6 root charge for the complete native regular correction. This
counts every incident actual face once at the named hub root. -/
theorem actualPaperNativeRootedBudget432(b:BudgetPoint)(hB:2≤b.B)(c:Clip)(hc:c.direct≤1)
    (β C:ℝ)(hC:0≤C)(o:Site n):
    (∑X:ActualNativeStartupHub432 n,if X.val.1=o then
        b.mass X.val.2 (actualPaperNativeRootedPrice432 b c β C X) else 0)≤
      (4*Fintype.card PlaqAxes:ℝ)* (Start.overhead b*(‖β‖*C*b.threshold^5)):=by
  let v:Cell n→ℝ:=fun p=>b.mass (touched p) (‖actualPaperNativeResidualCoeff432 c β p‖*C*b.threshold^5)
  have he:(∑X:ActualNativeStartupHub432 n,if X.val.1=o then b.mass X.val.2 (actualPaperNativeRootedPrice432 b c β C X) else 0)=
    ∑X:ActualNativeStartupHub432 n,if X.val.1=o then ∑p:Cell n,if X.val.2=touched p then v p else 0 else 0:=by
    apply Finset.sum_congr rfl;intro X _
    by_cases h:X.val.1=o
    · rw [if_pos h,if_pos h]
      unfold BudgetPoint.mass actualPaperNativeRootedPrice432
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro p _
      by_cases hp:X.val.2=touched p <;> simp [hp,eq_comm,v,BudgetPoint.mass]
    · simp [h]
  rw [he,ActualOldRootedFaceScalarAggregation.root_sum touched v o]
  let K:=Start.overhead b*(‖β‖*C*b.threshold^5)
  have ht0:=b.threshold_pos.le
  have hK:0≤K:=by unfold K Start.overhead;positivity
  have hprice(p:Cell n)(hp:o∈touched p):v p≤K:=by
    unfold v K BudgetPoint.mass Start.overhead
    have hs:(coverNumber b.B (touched p):ℝ)≤5^4:=by exact_mod_cast actualPaperNativeRootedFaceCover432 b hB p o hp
    have he:Real.exp (b.supportExponent*(coverNumber b.B (touched p):ℝ))≤Real.exp (b.supportExponent*5^4):=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs b.exponent_pos.le)
    have hp':‖actualPaperNativeResidualCoeff432 c β p‖*C*b.threshold^5≤‖β‖*C*b.threshold^5:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (actualPaperNativeRootedCoeffNorm432 c hc β p) hC) (pow_nonneg ht0 _)
    exact mul_le_mul he hp' (by positivity) (Real.exp_pos _).le
  calc
    _≤ ∑p:Cell n,if o∈touched p then K else 0:=by
      apply Finset.sum_le_sum;intro p _
      split_ifs with hp;exact hprice p hp;exact le_rfl
    _=(Fintype.card {p:Cell n//o∈touched p}:ℝ)*K:=by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Fintype.card_subtype]
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast actualPaperNativeRootedFaceCount432 o) hK

/-- Actual positive-face map for a fixed signed native channel is bijective.
This removes the signed average from the truly native residual sum. -/
def actualPaperNativePositiveFaceEquiv432(s:Signed):Cell n≃Cell n:=
  Equiv.ofBijective (fun p=>Key.positive ((s,p):Key n)) (by
    have hi:Function.Injective (fun p:Cell n=>Key.positive ((s,p):Key n)):=by
      intro p q h
      rcases p with ⟨x,a⟩;rcases q with ⟨y,b⟩
      have he:a=b:=(PlaqAxes.transform s).injective (congrArg Prod.snd h)
      subst b
      have hh:=congrArg Prod.fst h
      change Face.lower ((0:Site n),a) s x=Face.lower ((0:Site n),a) s y at hh
      simp only [Face.lower,affine,map_zero,zero_add,atFace,add_left_inj] at hh
      exact Prod.ext (add_left_cancel hh) rfl
    exact ⟨hi,Finite.injective_iff_surjective.mp hi⟩)
set_option maxHeartbeats 3000000 in
theorem actualPaperNativePositiveMaskedSum432(b:BudgetPoint)(U:Config SU.group n):
    share*∑i:Key n,masked b.threshold i.skin i.accrual U=
      ∑p:Cell n,masked b.threshold (touched p) (residual SU.group p) U:=by
  rw [Fintype.sum_prod_type (fun i:Key n=>masked b.threshold i.skin i.accrual U)]
  have he(s:Signed):(∑p:Cell n,masked b.threshold (Key.skin (s,p)) (Key.accrual (s,p)) U)=
      ∑p:Cell n,masked b.threshold (touched p) (residual SU.group p) U:=by
    calc
      _=∑p:Cell n,masked b.threshold (touched ((actualPaperNativePositiveFaceEquiv432 s) p))
        (residual SU.group ((actualPaperNativePositiveFaceEquiv432 s) p)) U:=by
        apply Finset.sum_congr rfl
        intro p _
        rw [Key.skin_positive,Key.accrual_def]
        rfl
      _=_:=Equiv.sum_comp (actualPaperNativePositiveFaceEquiv432 s) (fun p:Cell n=>masked b.threshold (touched p) (residual SU.group p) U)
  simp_rw [he]
  exact fair _
/-- Actual rooted scalar regular sum with its literal footprint mask equals
negative β times true residual in the existing native signed channel split. -/
theorem actualPaperNativeRootedMaskedTotal432(c:Clip)(b:BudgetPoint)(β:ℝ)(U:Config SU.group n):
    (∑X:ActualNativeStartupHub432 n,masked b.threshold X.val.2 (actualPaperNativeRootedScalar432 c β X) U)=
      -(β*share*Design.bulk c)*(∑i:Key n,masked b.threshold i.skin i.accrual U):=by
  have he(X:ActualNativeStartupHub432 n):masked b.threshold X.val.2 (actualPaperNativeRootedScalar432 c β X) U=
      ∑p:Cell n,if X.val.2=touched p then (-(β*Design.bulk c)*masked b.threshold (touched p) (residual SU.group p) U)/(touched p).card else 0:=by
    by_cases h:Healthy b.threshold X.val.2 U
    · rw [masked_eq _ _ _ _ h]
      unfold actualPaperNativeRootedScalar432
      apply Finset.sum_congr rfl;intro p _
      by_cases hp:X.val.2=touched p
      · rw [if_pos hp,if_pos hp.symm,masked_eq _ _ _ _ (hp ▸ h)]
        unfold actualPaperNativeResidualCoeff432
        ring
      · simp [hp,Ne.symm hp]
    · rw [masked_ne _ _ _ _ h]
      symm;apply Finset.sum_eq_zero;intro p _
      by_cases hp:X.val.2=touched p
      · rw [if_pos hp,masked_ne _ _ _ _ (hp ▸ h)];ring
      · simp [hp]
  simp_rw [he]
  rw [ActualOldRootedFaceScalarAggregation.aggregate touched (fun p=>⟨p.1,anchor_visit p⟩)]
  rw [←Finset.mul_sum,←actualPaperNativePositiveMaskedSum432]
  ring

/-- The actual rooted regular correction is a real native regular function
with unchanged local support, not a quotient of the old masked action. -/
theorem actualPaperNativeRootedRegular432(b:BudgetPoint)(c:Clip)(β:ℝ)(X:ActualNativeStartupHub432 n):
    b.Regular X.val.2 (actualPaperNativeRootedScalar432 c β X):=by
  let f:Cell n→Config SU.group n→ℝ:=fun p=>if touched p=X.val.2 then
      actualPaperNativeResidualCoeff432 c β p • residual SU.group p else 0
  have hterm(p:Cell n):b.Regular X.val.2 (f p):=by
    unfold f
    by_cases hp:touched p=X.val.2
    · rw [if_pos hp,←hp]
      exact Start.times_reg _ (residual_regular p b)
    · rw [if_neg hp]
      exact Start.zero_reg
  have hf:actualPaperNativeRootedScalar432 c β X=fun U=>∑p:Cell n,f p U:=by
    funext U
    unfold actualPaperNativeRootedScalar432
    apply Finset.sum_congr rfl;intro p _
    unfold f
    split_ifs <;> rfl
  rw [hf]
  have hs(U:Config SU.group n)(hU:Healthy b.threshold X.val.2 U):
      ContDiffAt ℝ (b.order:ℕ∞) (fun a=>∑p:Cell n,f p (increment U a)) 0:=
    ContDiffAt.sum (fun p _=>(hterm p).smooth U hU)
  refine ⟨fun U V h=>Finset.sum_congr rfl (fun p _=>(hterm p).sites U V h),
    Finset.measurable_fun_sum _ (fun p _=>(hterm p).borel),
    fun k U=>Finset.sum_congr rfl (fun p _=>(hterm p).symmetry k U),hs,
    fun U hU a l hl=>Next.Foundations.left_has a hl (hs U hU)⟩
/-- Exact all mixed rooted regular jets with the whole physical rooted
price above. Uniform constants before period, no diagonal shortcut. -/
theorem actualPaperNativeRootedMixed432(k pwr:ℕ):
    ∃ C δ:ℝ,0<C∧0<δ∧δ≤1∧∀b:BudgetPoint,b.order=k→b.power=pwr→b.threshold≤δ→
      ∀(n:Side)(c:Clip)(β:ℝ)(X:ActualNativeStartupHub432 n)(U:Config SU.group n),
      Healthy b.threshold X.val.2 U→∀j≤k,∀w:Fin j→Directions SU.group n,
      (∀i,b.dirBound X.val.1 (w i))→
      ‖iteratedFDeriv ℝ j (actualPaperNativeRootedScalar432 c β X ∘ increment U) 0 w‖≤actualPaperNativeRootedPrice432 b c β C X:=by
  obtain ⟨C,δ,hC,hδ,hδ1,hM⟩:=YM.WilsonStartup.NativeCore.actualPaperResidualMixedBudget432 SU.group k pwr
  refine ⟨C,δ,hC,hδ,hδ1,fun b hb hp hd n c β X U hU j hj w hw=>?_⟩
  let f:Cell n→Config SU.group n→ℝ:=fun p=>if touched p=X.val.2 then
      actualPaperNativeResidualCoeff432 c β p • residual SU.group p else 0
  have hterm(p:Cell n):b.Regular X.val.2 (f p):=by
    unfold f
    by_cases h:touched p=X.val.2
    · rw [if_pos h,←h]
      exact Start.times_reg _ (residual_regular p b)
    · rw [if_neg h]
      exact Start.zero_reg
  have hf:actualPaperNativeRootedScalar432 c β X ∘ increment U=fun a=>∑p:Cell n,f p (increment U a):=by
    funext a
    unfold actualPaperNativeRootedScalar432 Function.comp
    apply Finset.sum_congr rfl;intro p _
    unfold f
    split_ifs <;> rfl
  rw [hf,iteratedFDeriv_fun_sum_apply (fun p _=>((hterm p).smooth U hU).of_le (Nat.cast_le.mpr (hb.symm ▸ hj)))]
  rw [ContinuousMultilinearMap.sum_apply]
  apply (norm_sum_le ..).trans
  unfold actualPaperNativeRootedPrice432
  apply Finset.sum_le_sum;intro p _
  by_cases h:touched p=X.val.2
  · rw [if_pos h]
    have he:(fun a=>f p (increment U a))=actualPaperNativeResidualCoeff432 c β p • (residual SU.group p ∘ increment U):=by
      funext a;unfold f;rw [if_pos h];rfl
    rw [he,iteratedFDeriv_const_smul_apply ((residual_smooth p U).contDiffAt.of_le le_top),smul_apply,norm_smul]
    have hh:=hM b hb hp hd n p X.val.1 (h.symm ▸ X.property) U (h.symm ▸ hU) j hj w hw
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)
  · have he:(fun a=>f p (increment U a))=fun _=> (0:ℝ):=by funext a;simp [f,h]
    rw [he,if_neg h]
    simp
/-- Literal rooted all-source flat constant term vanishes. -/
theorem actualPaperNativeRootedZero432(c:Clip)(β:ℝ)(X:ActualNativeStartupHub432 n):
    actualPaperNativeRootedScalar432 c β X (1:Config SU.group n)=0:=by
  unfold actualPaperNativeRootedScalar432
  simp [residual_one]

/-- Actual rooted scalar log Hessian vanishes at flat, with no restrictions
on the two directions or nonwrapping subset; this is the genuine Ionic
seed cancellation before actual pipeline registration. -/
theorem actualPaperNativeRootedHessian432(c:Clip)(β:ℝ)(X:ActualNativeStartupHub432 n)
    (x y:Directions SU.group n):logHessian (actualPaperNativeRootedScalar432 c β X) x y=0:=by
  let f:Cell n→Directions SU.group n→ℝ:=fun p=>if touched p=X.val.2 then
      actualPaperNativeResidualCoeff432 c β p • (residual SU.group p ∘ increment 1) else 0
  have hterm(p:Cell n):ContDiffAt ℝ 2 (f p) 0:=by
    unfold f
    by_cases hp:touched p=X.val.2
    · rw [if_pos hp]
      exact ((residual_smooth p (1:Config SU.group n)).contDiffAt.of_le le_top).const_smul (actualPaperNativeResidualCoeff432 c β p)
    · rw [if_neg hp]
      exact contDiffAt_const
  unfold logHessian
  have hf:(fun a=>actualPaperNativeRootedScalar432 c β X (increment 1 a))=fun a=>∑p:Cell n,f p a:=by
    funext a
    unfold actualPaperNativeRootedScalar432
    apply Finset.sum_congr rfl;intro p _
    unfold f
    split_ifs <;> rfl
  rw [hf,iteratedFDeriv_fun_sum_apply (fun p _=>hterm p),ContinuousMultilinearMap.sum_apply]
  apply Finset.sum_eq_zero;intro p _
  unfold f
  by_cases hp:touched p=X.val.2
  · rw [if_pos hp,iteratedFDeriv_const_smul_apply ((residual_smooth p _).contDiffAt.of_le le_top),smul_apply]
    change actualPaperNativeResidualCoeff432 c β p • logHessian (residual SU.group p) x y=0
    rw [residual_hess,smul_zero]
  · rw [if_neg hp]
    simp

end
end Paper
#print axioms Paper.actualPaperNativeRootedScalarTotal432
#print axioms Paper.actualPaperNativeRootedFacePad432
#print axioms Paper.actualPaperNativeRootedFaceCover432
#print axioms Paper.actualPaperNativeRootedFaceCount432

#print axioms Paper.actualPaperNativeRootedCoeffNorm432
#print axioms Paper.actualPaperNativeRootedBudget432

#print axioms Paper.actualPaperNativePositiveMaskedSum432
#print axioms Paper.actualPaperNativeRootedMaskedTotal432

#print axioms Paper.actualPaperNativeRootedRegular432
#print axioms Paper.actualPaperNativeRootedMixed432
#print axioms Paper.actualPaperNativeRootedZero432

#print axioms Paper.actualPaperNativeRootedHessian432
