import Step05ActualOriginalNormalizedMeanGeneric432
import Step05ActualNativeLocalBothCompositionPrice432
import Step05ActualNativeBasedBankUniformJet432

/-! Actual compact predictor normalization has one fixed finite-dimensional
germ at the identity. Its derivative prices are independent of the native
fine/coarse period. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped ContDiff Topology Matrix BigOperators Matrix.Norms.L2Operator

theorem rawTopNativeActualNormalizedMeanFixedJet432:
    ∃C:ℝ,0≤C∧ContDiffAt ℝ ⊤
      (fun Q:Mat2=>actualFirstProtectedNormalizedMean432 Q) (1:Mat2)∧
      ∀k:ℕ,k ≤ 4 →  ‖iteratedFDeriv ℝ k
        (fun Q:Mat2=>actualFirstProtectedNormalizedMean432 Q) 1‖≤C:=by
  let f:Mat2→Mat2:=actualFirstProtectedNormalizedMean432
  let R:=fun Q:Mat2=>(Matrix.trace (star Q*Q)).re/2
  have hR:ContDiffAt ℝ ⊤ R (1:Mat2):=by
    have he:R=(fun Q:Mat2=>(∑i:Fin 2,∑j:Fin 2,((Q j i).re^2+(Q j i).im^2))/2):=by
      funext Q
      simp [R,Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Complex.mul_re,pow_two]
    rw [he]
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    have h:ContDiffAt ℝ ⊤ (fun Q:Mat2=>Q j i) 1:=(rawTopNativeMat2EntryCLM432 j i).contDiff.contDiffAt
    exact ((Complex.reCLM.contDiff.contDiffAt.comp _ h).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp _ h).pow 2)
  have hR0:0<R 1:=actualOldPhysicalMeanRadiusPositive432 1 one_ne_zero
  have hsqrt:ContDiffAt ℝ ⊤ (fun Q:Mat2=>Real.sqrt (R Q)) 1:=hR.sqrt hR0.ne'
  have hcast:ContDiffAt ℝ ⊤ (fun Q:Mat2=>((Real.sqrt (R Q):ℝ):ℂ)) 1:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ hsqrt
  have hinv:ContDiffAt ℝ ⊤ (fun Q:Mat2=>((Real.sqrt (R Q):ℝ):ℂ)⁻¹) 1:=
    hcast.inv (by exact_mod_cast (Real.sqrt_pos.2 hR0).ne')
  have hs:ContDiffAt ℝ ⊤ f 1:=hinv.smul contDiffAt_id
  let C:=∑j:Fin 5,‖iteratedFDeriv ℝ j.val f 1‖
  refine ⟨C,Finset.sum_nonneg (fun _ _=>norm_nonneg _),hs,?_⟩
  intro k hk
  let j:Fin 5:=⟨k,by omega⟩
  exact Finset.single_le_sum (f:=fun j:Fin 5=>‖iteratedFDeriv ℝ j.val f 1‖)
    (fun _ _=>norm_nonneg _) (Finset.mem_univ j)

theorem rawTopNativeActualNormalizedMeanCompositionJet432:
    ∃C:ℝ,0≤C∧∀(E:Type)[NormedAddCommGroup E][NormedSpace ℝ E],
       ∀(Q:E→Mat2)(x:E)(k:ℕ),k ≤ 4 → Q x=1→
       ContDiffAt ℝ k Q x→∀D:ℝ,
       (∀ i : ℕ, 1 ≤ i → i≤k→ ‖iteratedFDeriv ℝ i Q x‖≤D^i)→
       ‖iteratedFDeriv ℝ k (fun a=>actualFirstProtectedNormalizedMean432 (Q a)) x‖
           ≤k.factorial*C*D^k:=by
  obtain ⟨C,hC,hg,hJet⟩:=rawTopNativeActualNormalizedMeanFixedJet432
  refine ⟨C,hC,?_⟩
  intro E _ _ Q x k hk hQ hs D hD
  apply rawTopNativeLocalBothCompositionPrice432 Q actualFirstProtectedNormalizedMean432 x k hs
  · rw [hQ];exact hg.of_le (by simp)
  · intro i hi
    rw [hQ];exact hJet i (hi.trans hk)
  · exact hD
def rawTopNativeActualNormalizedMeanConst432:ℝ:=
  ∑j:Fin 5,‖iteratedFDeriv ℝ j.val actualFirstProtectedNormalizedMean432 (1:Mat2)‖

theorem rawTopNativeActualNormalizedMeanConstNonneg432:0≤rawTopNativeActualNormalizedMeanConst432:=
  Finset.sum_nonneg (fun _ _=>norm_nonneg _)

theorem rawTopNativeActualNormalizedMeanExplicitJet432
    {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
    (Q:E→Mat2)(x:E)(k:ℕ)(hk:k≤4)(hQ:Q x=1)(hs:ContDiffAt ℝ k Q x)(D:ℝ)
    (hD:∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i Q x‖≤D^i):
    ‖iteratedFDeriv ℝ k (fun a=>actualFirstProtectedNormalizedMean432 (Q a)) x‖
       ≤k.factorial*rawTopNativeActualNormalizedMeanConst432*D^k:=by
  obtain ⟨_,_,hg,_⟩:=rawTopNativeActualNormalizedMeanFixedJet432
  apply rawTopNativeLocalBothCompositionPrice432 Q actualFirstProtectedNormalizedMean432 x k hs
  · rw [hQ];exact hg.of_le (by simp)
  · intro i hi
    rw [hQ]
    let j:Fin 5:=⟨i,by omega⟩
    exact Finset.single_le_sum (f:=fun j:Fin 5=>‖iteratedFDeriv ℝ j.val actualFirstProtectedNormalizedMean432 (1:Mat2)‖)
      (fun _ _=>norm_nonneg _) (Finset.mem_univ j)
  · exact hD

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNormalizedMeanFixedJet432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNormalizedMeanCompositionJet432

#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNormalizedMeanExplicitJet432
