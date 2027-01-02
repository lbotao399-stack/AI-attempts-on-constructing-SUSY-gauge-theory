import Step05ActualNativeLaurentPartialRosterWeighted432

/-! Actual original physical Laurent exterior lift weighted absolute
convergence before periodization. True max-axis exterior insertion,
future coordinates reset exactly, partial signed exponent occurrence
roster retained; no generic quotient or arbitrary fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopNativeActualLaurentExteriorLiftWeighted432 {k:ℕ}(g:Fin k)
    (C:ActualPhysicalLaurentExterior432 k)(η η':ℝ)(hη':0≤η')(hη:η'<η)
    (hC:∀S:Finset (Fin 4),Summable (fun n=>rawTopNativeLaurentWeight432 η n*|C n S|))
    (S:Finset (Fin 4)):
    Summable (fun n=>rawTopNativeLaurentWeight432 η' n*|actualPhysicalLaurentLift432 g C n S|):=by
  classical
  let A:=ActualPhysicalLaurentLiftKey432 k g
  let M:=fun p:A=>rawTopNativeLaurentWeight432 η' p.2.2.1 * |C p.2.2.1 p.2.1.val|
  have hM0(p:A):0≤M p:=by unfold M rawTopNativeLaurentWeight432;positivity
  have hM:Summable M:=by
    apply (summable_sigma_of_nonneg hM0).mpr
    refine ⟨?_,(hasSum_fintype _).summable⟩
    intro j
    apply (summable_prod_of_nonneg (fun p=>hM0 ⟨j,p⟩)).mpr
    refine ⟨?_,(hasSum_fintype _).summable⟩
    intro T
    exact (rawTopNativeLaurentPartialRosterWeighted432 (g,j) (fun n=>C n T.val) η η' hη' hη (hC T.val)).1
  let f:=fun p:A=>if actualPhysicalLaurentLiftExterior432 g p=S then actualPhysicalLaurentLiftValue432 g C p else 0
  let φ:=actualPhysicalLaurentLiftExponent432 g
  let H:=fun p:A=>rawTopNativeLaurentWeight432 η' (φ p)*|f p|
  have hH0(p:A):0≤H p:=by unfold H rawTopNativeLaurentWeight432;positivity
  have hh(p:A):H p≤M p:=by
    have hs:|actualStationaryLaurentDivisionSign432 (p.2.2.1 (g,p.1))|=1:=by
      unfold actualStationaryLaurentDivisionSign432
      split <;>norm_num
    unfold H f
    split
    · unfold actualPhysicalLaurentLiftValue432 M
      rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,hs,one_mul,one_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      unfold rawTopNativeLaurentWeight432
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast rawTopNativeLaurentLiftLength432 g p) hη')
    · simp only [abs_zero,mul_zero];exact hM0 p
  have hH:Summable H:=Summable.of_nonneg_of_le hH0 hh hM
  have hPush:=rawTopNativeWeightedCoverPushforward432 φ f (rawTopNativeLaurentWeight432 η') (rawTopNativeLaurentWeightOne432 η' hη') hH
  have he(n):actualPhysicalLaurentLift432 g C n S=∑'p:A,if φ p=n then f p else 0:=by
    unfold actualPhysicalLaurentLift432 φ f
    apply tsum_congr
    intro p
    by_cases h1:actualPhysicalLaurentLiftExponent432 g p=n <;>by_cases h2:actualPhysicalLaurentLiftExterior432 g p=S <;>simp [h1,h2]
  simpa only [he] using hPush.1
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualLaurentExteriorLiftWeighted432
