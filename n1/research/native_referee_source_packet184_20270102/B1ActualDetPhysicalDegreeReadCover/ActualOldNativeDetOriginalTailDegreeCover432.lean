import ActualOldNativeDetTailIndividualProduct432
import ActualOldNativeDetCoverGeometric432
/-! Exact all-depth cover mass on the literal original nonlocal determinant
label subtype. The degree-first enumeration is a bijective reindex of
all original root/interior/endpoint scalar colors; repeats remain. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {E:Type}[Fintype E][DecidableEq E]
local notation "Col"=>E×Fin 3
local notation "Label"=>ActualFirstPhysicalDeterminantLabel432 E
abbrev ActualOldNativeDetWindowDegreeRoster432(E:Type):Type:=Σ k:ℕ,(E×Fin 3)×(E×Fin 3)×(Fin k→E×Fin 3)
def actualOldNativeDetWindowDegreeEquiv432:ActualOldNativeWindowTailRoster432 E≃ActualOldNativeDetWindowDegreeRoster432 E where
  toFun j:=⟨j.2.1,j.1,j.2.2.1,j.2.2.2⟩
  invFun j:=⟨j.2.1,j.1,j.2.2.1,j.2.2.2⟩
  left_inv:=by intro j;rcases j with ⟨i,k,x,w⟩;rfl
  right_inv:=by intro j;rcases j with ⟨k,i,x,w⟩;rfl

theorem actualOldNativeDetOriginalTailDegreeCover432(f:Label→ℝ)(hf:∀l,0≤f l)
    (W C:ℝ)(hWindow:∀ref:Bool,Summable (fun k:ℕ=>∑i:Col,∑x:Col,∑w:Fin k→Col,f (.windowTail ref i x k w))∧
      (∑'k:ℕ,∑i:Col,∑x:Col,∑w:Fin k→Col,f (.windowTail ref i x k w))≤W)
    (hCov:Summable (fun k:ℕ=>∑i:Col,∑w:Fin k→Col,f (.covarianceTail i k w))∧
      (∑'k:ℕ,∑i:Col,∑w:Fin k→Col,f (.covarianceTail i k w))≤C):
    Summable (fun l:ActualOldNativeDetOriginalTailLabel432 E=>f l.val) ∧
      (∑'l:ActualOldNativeDetOriginalTailLabel432 E,f l.val)≤2*W+C:=by
  classical
  let e:=actualOldNativeDetOriginalTailEquiv432 (E:=E)
  let F:=fun j:ActualOldNativeDetTailRoster432 E=>f (actualOldNativeDetTailDecode432 j)
  let w:=fun ref:Bool=>fun j:ActualOldNativeWindowTailRoster432 E=>f (.windowTail ref j.1 j.2.2.1 j.2.1 j.2.2.2)
  let wd:=fun ref:Bool=>fun j:ActualOldNativeDetWindowDegreeRoster432 E=>f (.windowTail ref j.2.1 j.2.2.1 j.1 j.2.2.2)
  let c:=fun j:ActualOldNativeCovTailRoster432 E=>f (.covarianceTail j.2.1 j.1 j.2.2)
  have hwd(ref:Bool):Summable (wd ref):=by
    apply (summable_sigma_of_nonneg (fun _=>hf _)).2
    refine ⟨fun _=>Summable.of_finite,?_⟩
    simpa only [tsum_fintype,Fintype.sum_prod_type,wd] using (hWindow ref).1
  have hw(ref:Bool):Summable (w ref):=by
    let eW:=actualOldNativeDetWindowDegreeEquiv432 (E:=E)
    exact eW.summable_iff.mpr (hwd ref)
  have hwSum(ref:Bool):(∑'j,w ref j)≤W:=by
    let eW:=actualOldNativeDetWindowDegreeEquiv432 (E:=E)
    have hEq:(∑'j,wd ref j)=(∑'j,w ref j):=(eW.tsum_eq (wd ref)).symm
    rw [←hEq,(hwd ref).tsum_sigma]
    simpa only [tsum_fintype,Fintype.sum_prod_type,wd] using (hWindow ref).2
  have hc:Summable c:=by
    apply (summable_sigma_of_nonneg (fun _=>hf _)).2
    refine ⟨fun _=>Summable.of_finite,?_⟩
    simpa only [tsum_fintype,Fintype.sum_prod_type,c] using hCov.1
  have hcSum:(∑'j,c j)≤C:=by
    rw [hc.tsum_sigma]
    simpa only [tsum_fintype,Fintype.sum_prod_type,c] using hCov.2
  have hF:Summable F:=by
    apply Summable.sum
    · exact hw false
    · apply Summable.sum
      · exact hw true
      · exact hc
  have hFsum:(∑'j,F j)≤2*W+C:=by
    have h1:Summable (F∘Sum.inl):=hw false
    have h2:=hF.comp_injective Sum.inr_injective
    have h21:Summable ((F∘Sum.inr)∘Sum.inl):=hw true
    have h22:Summable ((F∘Sum.inr)∘Sum.inr):=hc
    rw [Summable.tsum_sum h1 h2]
    change (∑'i:ActualOldNativeWindowTailRoster432 E,(F ∘ Sum.inl) i)+
      (∑'i:ActualOldNativeWindowTailRoster432 E⊕ActualOldNativeCovTailRoster432 E,(F ∘ Sum.inr) i)≤_
    rw [Summable.tsum_sum h21 h22]
    change (∑'j,w false j)+((∑'j,w true j)+(∑'j,c j))≤_
    linarith [hwSum false,hwSum true,hcSum]
  have he:Summable (fun l:ActualOldNativeDetOriginalTailLabel432 E=>f l.val):=e.summable_iff.mp hF
  refine ⟨he,?_⟩
  rw [←e.tsum_eq (fun l=>f l.val)]
  exact hFsum
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetOriginalTailDegreeCover432
