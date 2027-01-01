import OriginalActualWickAllOutputBound851

/-! EXACT same-label numerical difference bound of ORIGINAL full
three-list Wick path assignment, before absolute values. It uses
the same signed canonical output, same matching decoration and
physical h convention. Enlarged positive row radii paid explicitly;
no independent path or target multiplicity. -/
noncomputable section
open scoped BigOperators
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickRecordDecoration851
  ActualWickUniqueness851 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualOrderedPathProduct851 ActualExteriorCoefficientRead851 ActualGeneratedPathRow851
  ActualCanonicalOpenWord851 XuGap.MagneticGrid

/-- Scalar product difference with one genuine reserve: take t≥1,
base magnitudes a and actual differences d. Every changed product
factor is absorbed in a+t d, paying t^-1 exactly once. -/
theorem actualFiniteProductDifferenceReserve432 {I:Type}[DecidableEq I]
    (S:Finset I)(x y:I→ℂ)(a d:I→ℝ)(t:ℝ)(ht:1≤t)
    (ha:∀i,‖y i‖≤a i)(hd:∀i,‖x i-y i‖≤d i):
    t*‖(∏i∈S,x i)-(∏i∈S,y i)‖≤
      (∏i∈S,(a i+t*d i))-(∏i∈S,a i):=by
  have ha0:∀i,0≤a i:=fun i=>(norm_nonneg _).trans (ha i)
  have hd0:∀i,0≤d i:=fun i=>(norm_nonneg _).trans (hd i)
  have ht0:0≤t:=by linarith
  have hM0:∀i,0≤a i+t*d i:=fun i=>add_nonneg (ha0 i) (mul_nonneg ht0 (hd0 i))
  have hX:∀i,‖x i‖≤a i+t*d i:=by
    intro i
    calc
      _=‖(x i-y i)+y i‖:=by congr 1;abel
      _≤‖x i-y i‖+‖y i‖:=norm_add_le _ _
      _≤d i+a i:=add_le_add (hd i) (ha i)
      _≤_:=by have h:=mul_le_mul_of_nonneg_right ht (hd0 i);nlinarith
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih=>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    let X:=∏k∈S,x k
    let Y:=∏k∈S,y k
    let M:=∏k∈S,(a k+t*d k)
    let A:=∏k∈S,a k
    have hPX:‖X‖≤M:=by unfold X M;rw [norm_prod];exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun k _=>hX k)
    have hM:0≤M:=Finset.prod_nonneg (fun k _=>hM0 k)
    have hIA:0≤M-A:=by
      linarith only [ih,mul_nonneg ht0 (norm_nonneg (X-Y))]
    change t*‖x i*X-y i*Y‖≤(a i+t*d i)*M-a i*A
    have he:x i*X-y i*Y=(x i-y i)*X+y i*(X-Y):=by ring
    rw [he]
    calc
      _≤t*(‖(x i-y i)*X‖+‖y i*(X-Y)‖):=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) ht0
      _≤t*(d i*M+a i*‖X-Y‖):=by
        simp only [norm_mul]
        gcongr
        · exact hd i
        · exact hPX
        · exact ha i
      _=t*d i*M+a i*(t*‖X-Y‖):=by ring
      _≤t*d i*M+a i*(M-A):=add_le_add_left
        (mul_le_mul_of_nonneg_left ih (ha0 i)) _
      _=_:=by ring

variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

/-- Original assignment scalar difference: the skipped end has
coefficient 1 on both sides, never an extra pair or h cost. -/
theorem actualAssignedCoeffDifferenceReserve432
    (aP aM:∀i,O i→ℂ)(cP cM:∀i j,P i j→ℂ)
    (wo do_:∀i,O i→ℝ)(wp dp:∀i j,P i j→ℝ)
    (h t:ℝ)(ht:1≤t)(hh:0<h)
    (ho:∀i p,‖aM i p‖≤wo i p)(hp:∀i j p,‖cM i j p‖≤wp i j p)
    (hdO:∀i p,‖aP i p-aM i p‖≤do_ i p)(hdP:∀i j p,‖cP i j p-cM i j p‖≤dp i j p)
    (d:∀i,SlotChoice (O:=O) (P:=P) i):
    t*‖(∏i,actualAssignedCoeff aP cP h i (d i))-
         (∏i,actualAssignedCoeff aM cM h i (d i))‖≤
      ∏i,actualPathChoiceWeight (fun p=>wo i p+t*do_ i p)
        (fun j p=>wp i j p+t*dp i j p) h (d i):=by
  classical
  let base:=fun i=>actualPathChoiceWeight (wo i) (wp i) h (d i)
  let diff:=fun i=>match d i with
    | .inl p=>do_ i p
    | .inr (.inl p)=>dp i p.1 p.2/h^2
    | .inr (.inr _)=>0
  have hbase:∀i,‖actualAssignedCoeff aM cM h i (d i)‖≤base i:=
    fun i=>actualPathCoeffDominated (aM i) (cM i) (wo i) (wp i) h (ho i) (hp i) (d i)
  have hdif:∀i,‖actualAssignedCoeff aP cP h i (d i)-
      actualAssignedCoeff aM cM h i (d i)‖≤diff i:=by
    intro i
    rcases hi:d i with p|⟨p|p⟩
    · simpa [diff,actualAssignedCoeff,actualPathChoiceCoeff,hi] using hdO i p
    · simp only [diff,actualAssignedCoeff,actualPathChoiceCoeff,hi,←sub_div,norm_div,norm_pow,
        Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact div_le_div_of_nonneg_right (hdP i p.1 p.2) (sq_nonneg h)
    · simp [diff,actualAssignedCoeff,actualPathChoiceCoeff,hi]
  have hf:∀i,base i+t*diff i=actualPathChoiceWeight (fun p=>wo i p+t*do_ i p)
      (fun j p=>wp i j p+t*dp i j p) h (d i):=by
    intro i
    rcases hi:d i with p|⟨p|p⟩ <;> simp [base,diff,actualPathChoiceWeight,hi,add_div,mul_div_assoc]
  have hprod:=actualFiniteProductDifferenceReserve432 Finset.univ
    (fun i=>actualAssignedCoeff aP cP h i (d i))
    (fun i=>actualAssignedCoeff aM cM h i (d i)) base diff t ht hbase hdif
  simp_rw [hf] at hprod
  exact hprod.trans (sub_le_self _ (Finset.prod_nonneg (fun i _=>(norm_nonneg _).trans (hbase i))))

/-- SAME original signed assignment word. On a matching record the
two scalar products multiply one identical canonical output. This
gives the sum over all targets, no output-subset multiplicity. -/
theorem actualAssignedAllTargetsDifference432
    (aP aM:∀i,O i→ℂ)(cP cM:∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h t:ℝ)(ht:1≤t)(hh:0<h)
    (wo do_:∀i,O i→ℝ)(wp dp:∀i j,P i j→ℝ)
    (ho:∀i p,‖aM i p‖≤wo i p)(hp:∀i j p,‖cM i j p‖≤wp i j p)
    (hdO:∀i p,‖aP i p-aM i p‖≤do_ i p)(hdP:∀i j p,‖cP i j p-cM i j p‖≤dp i j p)
    (d:∀i,SlotChoice (O:=O) (P:=P) i)(z:ℂ)(hz:‖z‖=1):
    t*(∑out:Finset Out,‖actualOutputCoefficient out (z • actualOrderedProduct n
      (fun i=>assignedTrueKernel aP cP target h i (d i)))-
      actualOutputCoefficient out (z • actualOrderedProduct n
        (fun i=>assignedTrueKernel aM cM target h i (d i)))‖)≤
      ∏i,actualPathChoiceWeight (fun p=>wo i p+t*do_ i p)
        (fun j p=>wp i j p+t*dp i j p) h (d i):=by
  classical
  simp_rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul,map_smul]
  let w:=(List.finRange n).filterMap (fun i=>actualAssignedTarget target i (d i))
  simp only [smul_eq_mul,←mul_sub_right_distrib,←sub_mul,norm_mul,hz,one_mul]
  rw [←Finset.mul_sum,←List.prod_toFinset _ (List.nodup_finRange n),
    ←List.prod_toFinset _ (List.nodup_finRange n)]
  have he:(List.finRange n).toFinset=(Finset.univ:Finset (Fin n)):=by ext i;simp
  rw [he,←mul_assoc]
  have h0:=actualAssignedCoeffDifferenceReserve432 aP aM cP cM wo do_ wp dp h t ht hh
    ho hp hdO hdP d
  exact (mul_le_mul_of_nonneg_left (actualCanonicalAllTargets w) (by positivity)).trans
    (by rw [mul_one];exact h0)

/-- Exact common matching record: both numerical path banks have
the same generatedMatch predicate, one original signed output word,
and the same legitimate assignment. -/
theorem actualGeneratedPayloadDifferenceAllTargets432
    (aP aM:∀i,O i→ℂ)(cP cM:∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h t:ℝ)(ht:1≤t)(hh:0<h)
    (wo do_:∀i,O i→ℝ)(wp dp:∀i j,P i j→ℝ)
    (ho:∀i p,‖aM i p‖≤wo i p)(hp:∀i j p,‖cM i j p‖≤wp i j p)
    (hdO:∀i p,‖aP i p-aM i p‖≤do_ i p)(hdP:∀i j p,‖cP i j p-cM i j p‖≤dp i j p)
    (d:∀i,SlotChoice (O:=O) (P:=P) i):
    t*(∑out:Finset Out,‖generatedActualPayload aP cP target h out d-
      generatedActualPayload aM cM target h out d‖)≤
    actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
      (fun _ q=>actualPathChoiceKey q)
      (fun i q=>actualPathChoiceWeight (fun p=>wo i p+t*do_ i p)
        (fun j p=>wp i j p+t*dp i j p) h q) d:=by
  classical
  by_cases he:∃ u∈actualOrderedRecordRoster n,generatedMatch u d
  · obtain ⟨u,hu,hm⟩:=he
    have hu':u∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using hu
    have hsingle(a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(out:Finset Out):
        generatedActualPayload a c target h out d=actualRecordPathRead a c target h out u d:=by
      unfold generatedActualPayload
      rw [Finset.sum_eq_single u]
      · intro z hz hzu
        apply actualRecordPathMismatchZero
        intro hm'
        have hz':z∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using hz
        exact hzu (actualWickDecorationInjective _ (actualFinRangeSorted n) z u hz' hu'
          (funext (fun i=>(hm' i).trans (hm i).symm)))
      · intro hn;exact False.elim (hn hu)
    simp_rw [hsingle]
    have hv:=actualWickGeneratedValidDecoration (Function.Embedding.refl (Fin n))
      (List.finRange n) (List.nodup_finRange n) (actualFinRangeSorted n) u hu'
    have heq:actualRecordDecoration (Function.Embedding.refl (Fin n)) u.pairs=
      fun i=>actualChoiceDecoration851 (actualPathChoiceKey (d i)):=funext hm
    rw [heq] at hv
    unfold actualValidPathBareWeight851
    rw [if_pos hv]
    unfold actualRecordPathRead markedSlotValue
    unfold generatedMatch at hm
    simp only [hm,if_true]
    exact actualAssignedAllTargetsDifference432 aP aM cP cM target h t ht hh
      wo do_ wp dp ho hp hdO hdP d u.sign (actualWickSign _ u hu')
  · have hz(a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(out:Finset Out):
        generatedActualPayload a c target h out d=0:=by
      unfold generatedActualPayload
      exact Finset.sum_eq_zero (fun u hu=>actualRecordPathMismatchZero a c target h out u d
        (fun hm=>he ⟨u,hu,hm⟩))
    simp_rw [hz,sub_zero,norm_zero,Finset.sum_const_zero,mul_zero]
    apply (norm_nonneg _).trans
    exact actualGeneratedPayloadTerm aM cM target
      (fun i p=>wo i p+t*do_ i p) (fun i j p=>wp i j p+t*dp i j p) h ∅
      (fun i p=>(ho i p).trans (le_add_of_nonneg_right (mul_nonneg (by linarith) ((norm_nonneg _).trans (hdO i p))))))
      (fun i j p=>(hp i j p).trans (le_add_of_nonneg_right (mul_nonneg (by linarith) ((norm_nonneg _).trans (hdP i j p)))))) d

/-- Actual finite original all-target path difference. The row caps
s,b are for the enlarged positive weights base+t*actual_diff, with
explicit chosen reserve t≥1. This pays t^-1 once, no number of targets
or ordered monomial count. The actual h-weighted source multiplies
h^n outside this receiver exactly as before. -/
theorem actualOriginalFiniteBaseDifferenceAllTargets432
    (aP aM:∀i,O i→ℂ)(cP cM:∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h t b s:ℝ)(ht:1≤t)(hh:0<h)(hb:0<b)
    (wo do_:∀i,O i→ℝ)(wp dp:∀i j,P i j→ℝ)
    (ho:∀i p,‖aM i p‖≤wo i p)(hp:∀i j p,‖cM i j p‖≤wp i j p)
    (hdO:∀i p,‖aP i p-aM i p‖≤do_ i p)(hdP:∀i j p,‖cP i j p-cM i j p‖≤dp i j p)
    (hopen:∀i,∑p,wo i p+t*do_ i p≤s)
    (hpair:∀i,∑j,∑p,wp i j p+t*dp i j p≤b):
    t*(∑out:Finset Out,‖originalActualBaseRead aP cP target h out-
      originalActualBaseRead aM cM target h out‖)≤(s+2*(Real.sqrt b/h))^n:=by
  classical
  simp_rw [actualGeneratedBaseExact,←Finset.sum_sub_distrib]
  have ht0:0≤t:=by linarith
  have hu:0<Real.sqrt b/h:=div_pos (Real.sqrt_pos.2 hb) hh
  let W:=fun(d:∀i,SlotChoice (O:=O) (P:=P) i)=>
    actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
      (fun _ q=>actualPathChoiceKey q)
      (fun i q=>actualPathChoiceWeight (fun p=>wo i p+t*do_ i p)
        (fun j p=>wp i j p+t*dp i j p) h q) d
  calc
    _≤t*(∑out:Finset Out,∑d:∀i,SlotChoice (O:=O) (P:=P) i,
      ‖generatedActualPayload aP cP target h out d-generatedActualPayload aM cM target h out d‖):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _=>norm_sum_le _ _)) ht0
    _=∑d:∀i,SlotChoice (O:=O) (P:=P) i,
      t*(∑out:Finset Out,‖generatedActualPayload aP cP target h out d-
        generatedActualPayload aM cM target h out d‖):=by rw [Finset.sum_comm,Finset.mul_sum]
    _≤∑d,W d:=Finset.sum_le_sum (fun d _=>
      actualGeneratedPayloadDifferenceAllTargets432 aP aM cP cM target h t ht hh
        wo do_ wp dp ho hp hdO hdP d)
    _≤_:=by
      have bound:=actualFullPathMatchingAggregate851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q)
        (fun i q=>actualPathChoiceWeight (fun p=>wo i p+t*do_ i p)
          (fun j p=>wp i j p+t*dp i j p) h q)
        (Real.sqrt b/h) (s+2*(Real.sqrt b/h)) hu
        (fun i q=>actualPathWeightNonneg _ _ h
          (fun p=>add_nonneg ((norm_nonneg _).trans (ho i p))
            (mul_nonneg ht0 ((norm_nonneg _).trans (hdO i p))))
          (fun j p=>add_nonneg ((norm_nonneg _).trans (hp i j p))
            (mul_nonneg ht0 ((norm_nonneg _).trans (hdP i j p)))) q)
        (fun i=>actualGeneratedPathRow _ _ h b s hh hb (hopen i) (hpair i))
      simpa [W] using bound

end XuGap.ActualWickGeneratedBase851
