import ActualOldOrdinaryGramPhysicalContourFourier432
import ActualOldOrdinaryOriginalFreeEndEndpoint432
import ActualOldOrdinaryOriginalStoredPath432
/-! Literal historical corrector mixed physical index/lift:
ActualOccupiedCountableCorrectedCompression432 at 12304d6b,
native one-grid SU2 route, fine+ site spin or coarse− site spin,
residue and original centered smooth root. No claim missing
SameXBank byte-definitional identity or Paper color-basis entries. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1800000
abbrev ActualOldOrdinaryPhysicalFinePlus432(N:ℕ):=
  {i:(Fin 4→ZMod N)×Fin 4 // i.2.val < 2}
abbrev ActualOldOrdinaryPhysicalCoarseMinus432(M:ℕ):=
  {i:(Fin 4→ZMod M)×Fin 4 // 2 ≤ i.2.val}
abbrev ActualOldOrdinaryPhysicalCompression432(N M:ℕ):=
  ActualOldOrdinaryPhysicalFinePlus432 N ⊕ ActualOldOrdinaryPhysicalCoarseMinus432 M

def actualOldOrdinaryOriginalContourCellIndex432(N M L:ℕ)(hL:0<L)(i:ActualOldOrdinaryPhysicalCompression432 N M):
    ActualOldOrdinaryCompression432 L:=
  match i with
  | .inl f=>.inl ⟨actualOldOrdinaryOriginalFineCellIndex432 N L hL f.val.1 f.val.2,f.property⟩
  | .inr g=>.inr ⟨g.val.2,g.property⟩
def actualOldOrdinaryOriginalContourFineSite432(N M L:ℕ)(i:ActualOldOrdinaryPhysicalCompression432 N M):Fin 4→ZMod N:=
  match i with
  | .inl f=>f.val.1
  | .inr g=>actualOldOrdinaryOriginalSmoothRoot432 N M L g.val.1
def actualOldOrdinaryOriginalContourOffset432(N M L:ℕ)(hL:0<L)(i:ActualOldOrdinaryPhysicalCompression432 N M):LiftVector:=
  match actualOldOrdinaryOriginalContourCellIndex432 N M L hL i with
  | .inl f=>actualHistAliasOffset432 L f.val.1
  | .inr _=>0
def actualOldOrdinaryOriginalContourLift432(N M L:ℕ)(hL:0<L)(i j:ActualOldOrdinaryPhysicalCompression432 N M)(z:LiftVector):LiftVector:=
  fun μ=>(L:ℤ)*z μ+actualOldOrdinaryOriginalContourOffset432 N M L hL j μ-
    actualOldOrdinaryOriginalContourOffset432 N M L hL i μ
def actualOldOrdinaryOriginalContourEndpoint432(N M L:ℕ)(hL:0<L)(i j:ActualOldOrdinaryPhysicalCompression432 N M)(z:LiftVector):Prop:=
  actualOldOrdinaryOriginalRouteEnd432 N (actualOldOrdinaryOriginalContourFineSite432 N M L i)
    (canonicalRoute (actualOldOrdinaryOriginalContourLift432 N M L hL i j z))=
      actualOldOrdinaryOriginalContourFineSite432 N M L j

theorem actualOldOrdinaryOriginalSmoothRootInjective432(N M L:ℕ)[NeZero N][NeZero M]
    (hL:0<L)(hNM:N=L*M):Function.Injective (actualOldOrdinaryOriginalSmoothRoot432 N M L):=by
  intro x y h
  funext i
  have hx:(L*(x i).val+(L-1)/2)<N:=by
    have hv: (x i).val<M:=ZMod.val_lt _
    have h1:(L-1)/2<L:=by omega
    rw [hNM]
    nlinarith
  have hy:(L*(y i).val+(L-1)/2)<N:=by
    have hv: (y i).val<M:=ZMod.val_lt _
    have h1:(L-1)/2<L:=by omega
    rw [hNM]
    nlinarith
  have hh:=congrArg (fun v:Fin 4→ZMod N=>(v i).val) h
  change ((L*(x i).val+(L-1)/2:ℕ):ZMod N).val=((L*(y i).val+(L-1)/2:ℕ):ZMod N).val at hh
  rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at hh
  apply ZMod.val_injective
  nlinarith
theorem actualOldOrdinaryOriginalContourSiteIndexInjective432(N M L:ℕ)[NeZero N][NeZero M]
    (hL:0<L)(hNM:N=L*M):
    Function.Injective (fun i:ActualOldOrdinaryPhysicalCompression432 N M=>
      (actualOldOrdinaryOriginalContourFineSite432 N M L i,actualOldOrdinaryOriginalContourCellIndex432 N M L hL i)):=by
  intro i j h
  have hx:=congrArg Prod.fst h
  have hc:=congrArg Prod.snd h
  cases i with
  | inl f=>
    cases j with
    | inl g=>
      apply congrArg Sum.inl
      apply Subtype.ext
      apply Prod.ext
      · exact hx
      · exact congrArg (fun a:ActualOldOrdinaryFinePlus432 L=>a.val.2) (Sum.inl.inj hc)
    | inr g=>cases hc
  | inr f=>
    cases j with
    | inl g=>cases hc
    | inr g=>
      apply congrArg Sum.inr
      apply Subtype.ext
      apply Prod.ext
      · exact actualOldOrdinaryOriginalSmoothRootInjective432 N M L hL hNM hx
      · exact congrArg Subtype.val (Sum.inr.inj hc)
theorem actualOldOrdinaryOriginalContourOffsetBound432(N M L:ℕ)(hL:0<L)
    (i:ActualOldOrdinaryPhysicalCompression432 N M)(μ:Fin 4):
    (actualOldOrdinaryOriginalContourOffset432 N M L hL i μ).natAbs≤L/2:=by
  cases i with
  | inr g=>simp [actualOldOrdinaryOriginalContourOffset432,actualOldOrdinaryOriginalContourCellIndex432]
  | inl f=>
    unfold actualOldOrdinaryOriginalContourOffset432 actualOldOrdinaryOriginalContourCellIndex432 actualOldOrdinaryOriginalFineCellIndex432 actualHistAliasOffset432
    change (((((f.val.1 μ).val%L:ℕ):ℤ)-(((L-1)/2:ℕ):ℤ)).natAbs)≤L/2
    have hr: (f.val.1 μ).val%L<L:=Nat.mod_lt _ hL
    omega
theorem actualOldOrdinaryOriginalContourLiftLength432(N M L:ℕ)(hL:0<L)
    (i j:ActualOldOrdinaryPhysicalCompression432 N M)(d:LiftVector):
    (canonicalRoute (actualOldOrdinaryOriginalContourLift432 N M L hL i j d)).length≤
      L*(actualOrdinaryEllCoverLength432 d+4):=by
  rw [canonicalRoute_length]
  unfold actualOrdinaryEllCoverLength432
  calc
    _≤∑μ:Fin 4,(L*(d μ).natAbs+L/2+L/2):=by
      apply Finset.sum_le_sum;intro μ _
      unfold actualOldOrdinaryOriginalContourLift432
      apply (Int.natAbs_sub_le _ _).trans
      apply Nat.add_le_add
      · apply (Int.natAbs_add_le _ _).trans
        rw [Int.natAbs_mul,Int.natAbs_natCast]
        exact Nat.add_le_add_left (actualOldOrdinaryOriginalContourOffsetBound432 N M L hL j μ) _
      · exact actualOldOrdinaryOriginalContourOffsetBound432 N M L hL i μ
    _≤_:=by rw [Nat.mul_add,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum];simp [nsmul_eq_mul];omega

theorem actualOldOrdinaryOriginalContourTargetInjective432(N M L:ℕ)[NeZero N][NeZero M]
    (hL:0<L)(hNM:N=L*M)(i:ActualOldOrdinaryPhysicalCompression432 N M)(d:LiftVector):
    Set.InjOn (actualOldOrdinaryOriginalContourCellIndex432 N M L hL)
      {j:ActualOldOrdinaryPhysicalCompression432 N M|actualOldOrdinaryOriginalContourEndpoint432 N M L hL i j d}:=by
  intro x hx y hy hc
  have he:actualOldOrdinaryOriginalContourLift432 N M L hL i x d=actualOldOrdinaryOriginalContourLift432 N M L hL i y d:=by
    funext μ
    unfold actualOldOrdinaryOriginalContourLift432 actualOldOrdinaryOriginalContourOffset432
    rw [hc]
  have hx':actualOldOrdinaryOriginalRouteEnd432 N (actualOldOrdinaryOriginalContourFineSite432 N M L i)
    (canonicalRoute (actualOldOrdinaryOriginalContourLift432 N M L hL i x d))=actualOldOrdinaryOriginalContourFineSite432 N M L x:=hx
  have hy':actualOldOrdinaryOriginalRouteEnd432 N (actualOldOrdinaryOriginalContourFineSite432 N M L i)
    (canonicalRoute (actualOldOrdinaryOriginalContourLift432 N M L hL i y d))=actualOldOrdinaryOriginalContourFineSite432 N M L y:=hy
  rw [he] at hx'
  exact actualOldOrdinaryOriginalContourSiteIndexInjective432 N M L hL hNM (Prod.ext (hx'.symm.trans hy') hc)
theorem actualOldOrdinaryOriginalContourSourceInjective432(N M L:ℕ)[NeZero N][NeZero M]
    (hL:0<L)(hNM:N=L*M)(j:ActualOldOrdinaryPhysicalCompression432 N M)(d:LiftVector):
    Set.InjOn (actualOldOrdinaryOriginalContourCellIndex432 N M L hL)
      {i:ActualOldOrdinaryPhysicalCompression432 N M|actualOldOrdinaryOriginalContourEndpoint432 N M L hL i j d}:=by
  intro x hx y hy hc
  have he:actualOldOrdinaryOriginalContourLift432 N M L hL x j d=actualOldOrdinaryOriginalContourLift432 N M L hL y j d:=by
    funext μ
    unfold actualOldOrdinaryOriginalContourLift432 actualOldOrdinaryOriginalContourOffset432
    rw [hc]
  have hx':actualOldOrdinaryOriginalRouteEnd432 N (actualOldOrdinaryOriginalContourFineSite432 N M L x)
    (canonicalRoute (actualOldOrdinaryOriginalContourLift432 N M L hL x j d))=actualOldOrdinaryOriginalContourFineSite432 N M L j:=hx
  have hy':actualOldOrdinaryOriginalRouteEnd432 N (actualOldOrdinaryOriginalContourFineSite432 N M L y)
    (canonicalRoute (actualOldOrdinaryOriginalContourLift432 N M L hL y j d))=actualOldOrdinaryOriginalContourFineSite432 N M L j:=hy
  rw [he] at hx'
  have hs:actualOldOrdinaryOriginalContourFineSite432 N M L x=actualOldOrdinaryOriginalContourFineSite432 N M L y:=by
    funext μ
    have hh:=congrFun (hx'.trans hy'.symm) μ
    rw [actualOldOrdinaryOriginalCanonicalRouteEnd432,actualOldOrdinaryOriginalCanonicalRouteEnd432] at hh
    exact add_right_cancel hh
  exact actualOldOrdinaryOriginalContourSiteIndexInjective432 N M L hL hNM (Prod.ext hs hc)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalSmoothRootInjective432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalContourSiteIndexInjective432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalContourOffsetBound432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalContourLiftLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalContourTargetInjective432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalContourSourceInjective432
