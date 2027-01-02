import ActualOldNativeRootLogTracePrice432
import ActualOldNativeFirstPhysicalContourFiniteBank432
import ActualOldNativeFirstW1CorrectorFullRow432
import OriginalActualCenteredCellLabelCount851
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualCenteredCellLabelCount851 XuGap.ActualReplicaPlaquette851
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualOldNativeCompressionRootParentIndexInjective432(L:ℕ)(hL:0<L)(hn:n=L*m):
    Function.Injective (fun i:ActualOldNativeSpinCompression432 n m=>
      (actualOldNativeCompressionRootParent432 L i,actualOldNativeCompressionCellIndex432 L hL i)):=by
  intro i j h
  have hp:=congrArg Prod.fst h
  have hc:=congrArg Prod.snd h
  cases i with
  | inl f=>
    cases j with
    | inl g=>
      apply congrArg Sum.inl
      apply Subtype.ext
      apply Prod.ext
      · apply nativeCenteredDigitInjective L hL hn
        apply Prod.ext
        · exact hp
        · exact congrArg (fun a:ActualOldNativeCellFinePlus432 L=>a.val.1) (Sum.inl.inj hc)
      · exact congrArg (fun a:ActualOldNativeCellFinePlus432 L=>a.val.2) (Sum.inl.inj hc)
    | inr g=>cases hc
  | inr f=>
    cases j with
    | inl g=>cases hc
    | inr g=>
      apply congrArg Sum.inr
      apply Subtype.ext
      apply Prod.ext
      · apply siteCoordInjective
        intro μ
        exact congrArg (fun x:NativeSite m=>x μ) hp
      · exact congrArg Subtype.val (Sum.inr.inj hc)

theorem actualOldNativeCompressionRootParentCard432(L:ℕ)(hL:0<L)(hn:n=L*m)(x:NativeSite m):
    ((Finset.univ:Finset (ActualOldNativeSpinCompression432 n m)).filter
      (fun i=>actualOldNativeCompressionRootParent432 L i=x)).card≤4*L^4+4:=by
  classical
  let S:=((Finset.univ:Finset (ActualOldNativeSpinCompression432 n m)).filter
      (fun i=>actualOldNativeCompressionRootParent432 L i=x))
  have hi:Set.InjOn (actualOldNativeCompressionCellIndex432 L hL) (S:Set (ActualOldNativeSpinCompression432 n m)):=by
    intro i hi j hj he
    exact actualOldNativeCompressionRootParentIndexInjective432 L hL hn
      (Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) he)
  exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans
    (by simpa using actualOldNativeFirstCorrectorCellCard432 L)

theorem actualOldNativeRootLogPhysicalParentPrice432(L:ℕ)(hL:0<L)(hn:n=L*m)(x:NativeSite m)
    (raw flat:ActualOldNativeRootContourFamily432 (ActualOldNativeSpinCompression432 n m) Read)
    (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
    (lo hi:ℝ)(hlo:0<lo)(hhi:0≤hi)
    (keep:∀i,Finset ((raw.bank 0).Path i i))(B:ℝ)(hB:0≤B)
    (hr:∀i p,p∈keep i→IntervalIntegrable (actualOldNativeRootContourIntegrand432 raw lo hi i p) volume 0 1)
    (hf:∀i p,p∈keep i→IntervalIntegrable (actualOldNativeRootContourIntegrand432 flat lo hi i (matchPath i p)) volume 0 1)
    (h:∀i t,t∈Set.Icc (0:ℝ) 1→∀a:Fin 3,∑p∈keep i,(raw.bank 0).weight i i p*
        ‖(raw.bank (actualOldNativeCompressionContourPoint432 lo hi t)).coeff i i
          ((raw.shape _).shape i i p) a a-
          (flat.bank (actualOldNativeCompressionContourPoint432 lo hi t)).coeff i i
          ((flat.shape _).shape i i (matchPath i p)) a a‖≤B):
    (∑i∈((Finset.univ:Finset (ActualOldNativeSpinCompression432 n m)).filter
      (fun i=>actualOldNativeCompressionRootParent432 L i=x)),∑p∈keep i,
        (raw.bank 0).weight i i p*‖actualOldNativeRootLogPathDifference432 raw flat matchPath lo hi i p‖)≤
       ((4*L^4+4:ℕ):ℝ)*((actualOldNativeContourLogBound432 lo hi*hi/4)*(3*B)):=by
  classical
  let S:=((Finset.univ:Finset (ActualOldNativeSpinCompression432 n m)).filter
    (fun i=>actualOldNativeCompressionRootParent432 L i=x))
  let C:=actualOldNativeContourLogBound432 lo hi*hi/4*(3*B)
  have hC:0≤C:=by dsimp [C,actualOldNativeContourLogBound432];positivity
  calc
    _≤∑i∈S,C:=by
      apply Finset.sum_le_sum
      intro i _
      exact actualOldNativeRootLogFiniteCompleteColorPrice432 raw flat matchPath lo hi hlo hhi
        i (keep i) B hB (hr i) (hf i) (h i)
    _=(S.card:ℝ)*C:=by simp
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldNativeCompressionRootParentCard432 L hL hn x) hC
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionRootParentIndexInjective432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionRootParentCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootLogPhysicalParentPrice432
