import Step05ActualNativeLaurentLength432
import Step05ActualNativeWeightedCoverPushforward432

/-! True actual relative Laurent monomial division weighted absolute
mass, using every numbered signed partial occurrence. One division
costs one exponent moment absorbed by strictly shrinking contour
width; no torus volume factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

def rawTopNativeLaurentWeight432 {k:ℕ}(η:ℝ)(n:ActualStationaryLaurentExponent432 k):ℝ:=
  Real.exp (η*(rawTopNativeLaurentLength432 n:ℝ))

theorem rawTopNativeLaurentWeightOne432 {k:ℕ}(η:ℝ)(hη:0≤η)(n:ActualStationaryLaurentExponent432 k):
    1≤rawTopNativeLaurentWeight432 η n:=by
  unfold rawTopNativeLaurentWeight432
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem rawTopNativeActualLaurentDivisionWeighted432 {k:ℕ}(q:Fin k×Fin 4)
    (C:ActualStationaryLaurentExponent432 k→ℝ)(η η':ℝ)(hη':0≤η')(hη:η'<η)
    (hC:Summable (fun n=>rawTopNativeLaurentWeight432 η n*|C n|)):
    let F:=fun n=>rawTopNativeLaurentWeight432 η' n*|actualStationaryLaurentDivCoeff432 q C n|
    Summable F∧∑'n,F n≤(η-η')⁻¹*∑'n,rawTopNativeLaurentWeight432 η n*|C n|:=by
  classical
  intro F
  let A:=ActualStationaryLaurentDivisionKey432 k q
  let H:=fun p:A=>rawTopNativeLaurentWeight432 η' (actualStationaryLaurentDivExponent432 q p)*
    |actualStationaryLaurentDivValue432 q C p|
  let M:=fun n:ActualStationaryLaurentExponent432 k=>
    (η-η')⁻¹*(rawTopNativeLaurentWeight432 η n*|C n|)
  have hM:Summable M:=hC.mul_left _
  have hM0(n):0≤M n:=by unfold M rawTopNativeLaurentWeight432;positivity
  have hH0(p:A):0≤H p:=by unfold H rawTopNativeLaurentWeight432;positivity
  have hHpt(p:A):H p≤rawTopNativeLaurentWeight432 η' p.1*|C p.1|:=by
    have hsign:|actualStationaryLaurentDivisionSign432 (p.1 q)|=1:=by
      unfold actualStationaryLaurentDivisionSign432
      split <;>norm_num
    unfold H actualStationaryLaurentDivValue432
    rw [abs_mul,hsign,one_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold rawTopNativeLaurentWeight432
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast rawTopNativeLaurentDivisionLength432 q p) hη')
  have hInner(n:ActualStationaryLaurentExponent432 k):
      (∑j:Fin ((n q).natAbs),H ⟨n,j⟩)≤M n:=by
    calc
      _≤∑j:Fin ((n q).natAbs),rawTopNativeLaurentWeight432 η' n*|C n|:=Finset.sum_le_sum (fun j _=>hHpt ⟨n,j⟩)
      _=((n q).natAbs:ℝ)*(rawTopNativeLaurentWeight432 η' n*|C n|):=by simp [nsmul_eq_mul]
      _≤(rawTopNativeLaurentLength432 n:ℝ)*(rawTopNativeLaurentWeight432 η' n*|C n|):=
        mul_le_mul_of_nonneg_right (by exact_mod_cast rawTopNativeLaurentCoordinateLength432 n q) (by unfold rawTopNativeLaurentWeight432;positivity)
      _≤M n:=by
        unfold M rawTopNativeLaurentWeight432
        have h:=mul_le_mul_of_nonneg_right (actualLaurentDivisionWidth432 η η' (rawTopNativeLaurentLength432 n) hη) (abs_nonneg (C n))
        simpa only [mul_assoc] using h
  have hInnerS:Summable (fun n:ActualStationaryLaurentExponent432 k=>∑'j:Fin ((n q).natAbs),H ⟨n,j⟩):=
    Summable.of_nonneg_of_le (fun _=>tsum_nonneg (fun _=>hH0 _))
      (fun n=>by simpa only [tsum_fintype] using hInner n) hM
  have hH:Summable H:=(summable_sigma_of_nonneg hH0).mpr ⟨fun _=> (hasSum_fintype _).summable,hInnerS⟩
  have hTotal:∑'p:A,H p≤∑'n,M n:=by
    rw [hH.tsum_sigma' (fun _=> (hasSum_fintype _).summable)]
    exact hInnerS.tsum_le_tsum (fun n=>by simpa only [tsum_fintype] using hInner n) hM
  have hPush:=rawTopNativeWeightedCoverPushforward432 (actualStationaryLaurentDivExponent432 q)
    (actualStationaryLaurentDivValue432 q C) (rawTopNativeLaurentWeight432 η')
    (rawTopNativeLaurentWeightOne432 η' hη') hH
  refine ⟨hPush.1,hPush.2.trans ?_⟩
  exact hTotal.trans_eq (by unfold M;rw [tsum_mul_left])

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLaurentWeightOne432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualLaurentDivisionWeighted432
