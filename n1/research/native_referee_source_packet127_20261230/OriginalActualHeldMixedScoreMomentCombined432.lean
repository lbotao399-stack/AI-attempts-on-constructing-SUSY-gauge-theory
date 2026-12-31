import OriginalActualHeldMixedBellBudget432
import OriginalActualHeldMixedBellBudget432
import OriginalActualHeldScorePrice432
import OriginalActualFullIncidentNativeCombined432

/-! Exact mixed direction score source and L² on the actual selected
real comparison marginal. No independent derivative marks are sampled. -/
noncomputable section
open Set Matrix MeasureTheory
open scoped BigOperators ENNReal
namespace XuGap.OriginalActualHeldMixedScoreMomentCombined432
open OriginalActualHeldMixedBell432 OriginalActualHeldMixedBellBudget432
open OriginalActualHeldScorePrice432
variable {M:Type*} {I:Type}

def protectedMixed (A:Set (I→ℝ)) (F:List M→(I→ℝ)→ℂ) (l:List M) (z:I→ℝ):ℂ:=by
  classical
  exact if z∈A then blockSum (fun b=>F b z) (partitions l) else 0

theorem blockTerm_measurable (F:List M→(I→ℝ)→ℂ) (L:List (List M))
    (h:∀ b∈L,Measurable (F b)):
    Measurable (fun z=>blockTerm (fun b=>F b z) L):=by
  induction L with
  | nil=>simp [blockTerm]
  | cons b L ih=>
    change Measurable (fun z=>F b z*blockTerm (fun c=>F c z) L)
    exact (h b List.mem_cons_self).mul (ih (fun c hc=>h c (List.mem_cons_of_mem _ hc)))

theorem blockSum_measurable (F:List M→(I→ℝ)→ℂ) (P:List (List (List M)))
    (h:∀ L∈P,∀ b∈L,Measurable (F b)):
    Measurable (fun z=>blockSum (fun b=>F b z) P):=by
  induction P with
  | nil=>simp [blockSum]
  | cons L P ih=>
    change Measurable (fun z=>blockTerm (fun b=>F b z) L+blockSum (fun b=>F b z) P)
    exact (blockTerm_measurable F L (h L List.mem_cons_self)).add
      (ih (fun K hK b hb=>h K (List.mem_cons_of_mem _ hK) b hb))

theorem protectedMixed_measurable (A:Set (I→ℝ)) (F:List M→(I→ℝ)→ℂ) (l:List M)
    (hA:MeasurableSet A) (hF:∀ L∈partitions l,∀ b∈L,Measurable (F b)):
    Measurable (protectedMixed A F l):=by
  classical
  unfold protectedMixed
  exact Measurable.ite hA (blockSum_measurable F (partitions l) hF) measurable_const

variable [Fintype I]

theorem protectedMixed_price (A:Set (I→ℝ)) (F:List M→(I→ℝ)→ℂ) (l:List M)
    (B:ℝ) (hB:1≤B)
    (h:∀ z∈A,∀ L∈partitions l,∀ b∈L,‖F b z‖≤B*(1+energy z)) (z:I→ℝ):
    ‖protectedMixed A F l z‖≤((partitions l).length:ℝ)*B^l.length*(1+energy z)^l.length:=by
  classical
  have hE:0≤energy z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  by_cases hz:z∈A
  · rw [protectedMixed,if_pos hz]
    have h1:1≤B*(1+energy z):=by nlinarith
    have hh:=actual_mixed_score_norm l (fun b=>F b z) (B*(1+energy z)) h1 (h z hz)
    simpa [mul_pow,mul_assoc] using hh
  · rw [protectedMixed,if_neg hz,norm_zero]
    positivity

theorem actual_mixed_score_supplier (A:Set (I→ℝ)) (F:List M→(I→ℝ)→ℂ) (l:List M)
    (B:ℝ) (hB:1≤B) (hA:MeasurableSet A)
    (hF:∀ L∈partitions l,∀ b∈L,Measurable (F b))
    (h:∀ z∈A,∀ L∈partitions l,∀ b∈L,‖F b z‖≤B*(1+energy z)):
    let P:=fun z=>‖protectedMixed A F l z‖
    let S:=((partitions l).length:ℝ)*B^l.length
    0≤S ∧ Measurable P ∧ (∀ z,‖protectedMixed A F l z‖≤P z) ∧
      ∀ z,0≤P z ∧ P z≤S*(1+∑ i,(z i)^2)^l.length:=by
  dsimp only
  refine ⟨by positivity,(protectedMixed_measurable A F l hA hF).norm,
    fun z=>le_rfl,fun z=>⟨norm_nonneg _,?_⟩⟩
  simpa [energy] using protectedMixed_price A F l B hB h z

variable [DecidableEq I]
theorem actual_selected_marginal_mixed_score_LTwo {ι:Type} [Fintype ι] [DecidableEq ι]
    (A:Set (I→ℝ)) (F:List M→(I→ℝ)→ℂ) (l:List M)
    (C:Matrix ι ι ℝ) (e:I↪ι) (y a0 K B:ℝ)
    (hy:0<y) (ha:0<a0) (hK:0<K) (hB:1≤B)
    (hC:C.PosDef) (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (hA:MeasurableSet A) (hF:∀ L∈partitions l,∀ b∈L,Measurable (F b))
    (h:∀ z∈A,∀ L∈partitions l,∀ b∈L,‖F b z‖≤B*(1+energy z)):
    let D:=(y/a0) • C.submatrix e e
    let S:=((partitions l).length:ℝ)*B^l.length
    (∫⁻ z,ENNReal.ofReal (‖protectedMixed A F l z‖^2)
      ∂originalGaussianMeasure944 D⁻¹)≤
        ENNReal.ofReal (S^2*((2*l.length).factorial:ℝ)*
        (4*(1+(y/a0)*K)*((Fintype.card I:ℝ)+1))^(2*l.length)*Real.exp (3/4)):=by
  dsimp only
  obtain ⟨_,hcap',hq,hqC⟩:=originalSelectedRealCovariance944 C hC hcap hy ha e
  have hs:=actual_mixed_score_supplier A F l B hB hA hF h
  dsimp only at hs
  exact originalSelectedGaussianScoreLTwo944 _ _
    (mul_pos (div_pos hy ha) hK) hs.1 hq hqC hcap' l.length
    (fun z=>‖protectedMixed A F l z‖) hs.2.2.2

end XuGap.OriginalActualHeldMixedScoreMomentCombined432
#print axioms XuGap.OriginalActualHeldMixedScoreMomentCombined432.blockTerm_measurable
#print axioms XuGap.OriginalActualHeldMixedScoreMomentCombined432.blockSum_measurable
#print axioms XuGap.OriginalActualHeldMixedScoreMomentCombined432.protectedMixed_measurable
#print axioms XuGap.OriginalActualHeldMixedScoreMomentCombined432.protectedMixed_price
#print axioms XuGap.OriginalActualHeldMixedScoreMomentCombined432.actual_mixed_score_supplier
#print axioms XuGap.OriginalActualHeldMixedScoreMomentCombined432.actual_selected_marginal_mixed_score_LTwo
