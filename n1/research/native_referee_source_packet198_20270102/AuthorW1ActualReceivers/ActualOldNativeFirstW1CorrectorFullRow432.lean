import ActualOldNativeScheduledPairBorel432
import ActualOldNativeCompressionCorrectorPaths432
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {n m:ℕ}[NeZero n][NeZero m]
attribute [local instance] Classical.propDecidable
def actualOldNativeFirstCorrectorHit432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (i j:ActualOldNativeSpinCompression432 n m)(d:LiftVector):Prop:=
  endSigned (actualOldNativeCompressionFineSite432 L hL hn i)
    (canonicalRoute (actualOldNativeCompressionLift432 L hL i j d))=
  actualOldNativeCompressionFineSite432 L hL hn j
theorem actualOldNativeFirstCorrectorSiteCellInjective432(L:ℕ)(hL:0<L)(hn:n=L*m):
 Function.Injective (fun i:ActualOldNativeSpinCompression432 n m=>
  (actualOldNativeCompressionFineSite432 L hL hn i,actualOldNativeCompressionCellIndex432 L hL i)):=by
 intro i j h
 have hx:=congrArg Prod.fst h
 have hc:=congrArg Prod.snd h
 cases i with
 | inl f =>
   cases j with
   | inl g =>
     apply congrArg Sum.inl
     apply Subtype.ext
     apply Prod.ext
     · exact hx
     · exact congrArg (fun a:ActualOldNativeCellFinePlus432 L=>a.val.2) (Sum.inl.inj hc)
   | inr g => cases hc
 | inr f =>
   cases j with
   | inl g=>cases hc
   | inr g=>
     apply congrArg Sum.inr
     apply Subtype.ext
     apply Prod.ext
     · have hh:=congrArg (physicalParent (m:=m) L) hx
       simpa [actualOldNativeCompressionFineSite432,fineCenterParent] using hh
     · exact congrArg Subtype.val (Sum.inr.inj hc)
theorem actualOldNativeFirstCorrectorTargetInjective432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (i:ActualOldNativeSpinCompression432 n m)(d:LiftVector):
 Set.InjOn (actualOldNativeCompressionCellIndex432 L hL)
   {j:ActualOldNativeSpinCompression432 n m|actualOldNativeFirstCorrectorHit432 L hL hn i j d}:=by
 intro x hx y hy hc
 have he:actualOldNativeCompressionLift432 L hL i x d=
   actualOldNativeCompressionLift432 L hL i y d:=by
   funext μ
   unfold actualOldNativeCompressionLift432 actualOldNativeCompressionOffset432
   rw [hc]
 have hx':endSigned (actualOldNativeCompressionFineSite432 L hL hn i)
    (canonicalRoute (actualOldNativeCompressionLift432 L hL i x d))=
    actualOldNativeCompressionFineSite432 L hL hn x:=hx
 have hy':endSigned (actualOldNativeCompressionFineSite432 L hL hn i)
    (canonicalRoute (actualOldNativeCompressionLift432 L hL i y d))=
    actualOldNativeCompressionFineSite432 L hL hn y:=hy
 rw [he] at hx'
 exact actualOldNativeFirstCorrectorSiteCellInjective432 L hL hn (Prod.ext (hx'.symm.trans hy') hc)
theorem actualOldNativeFirstCorrectorSourceInjective432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (j:ActualOldNativeSpinCompression432 n m)(d:LiftVector):
 Set.InjOn (actualOldNativeCompressionCellIndex432 L hL)
   {i:ActualOldNativeSpinCompression432 n m|actualOldNativeFirstCorrectorHit432 L hL hn i j d}:=by
 intro x hx y hy hc
 have he:actualOldNativeCompressionLift432 L hL x j d=
   actualOldNativeCompressionLift432 L hL y j d:=by
   funext μ
   unfold actualOldNativeCompressionLift432 actualOldNativeCompressionOffset432
   rw [hc]
 have hx':endSigned (actualOldNativeCompressionFineSite432 L hL hn x)
    (canonicalRoute (actualOldNativeCompressionLift432 L hL x j d))=
    actualOldNativeCompressionFineSite432 L hL hn j:=hx
 have hy':endSigned (actualOldNativeCompressionFineSite432 L hL hn y)
    (canonicalRoute (actualOldNativeCompressionLift432 L hL y j d))=
    actualOldNativeCompressionFineSite432 L hL hn j:=hy
 rw [he] at hx'
 have hs:actualOldNativeCompressionFineSite432 L hL hn x=
    actualOldNativeCompressionFineSite432 L hL hn y:=by
   apply siteCoordInjective
   intro μ
   have hh:=congrArg (fun q:Site n=>actualOldNativeCoord432 q μ) (hx'.trans hy'.symm)
   rw [actualOldNativeCoordEndSigned432,actualOldNativeCoordEndSigned432] at hh
   exact add_right_cancel hh
 exact actualOldNativeFirstCorrectorSiteCellInjective432 L hL hn (Prod.ext hs hc)
theorem actualOldNativeFirstCorrectorCellCard432(L:ℕ):
 Fintype.card (ActualOldNativeCellCompression432 L)≤4*L^4+4:=by
 unfold ActualOldNativeCellCompression432
 rw [Fintype.card_sum]
 have hp:Fintype.card (ActualOldNativeCellFinePlus432 L)≤Fintype.card (ActualOldNativeCellSpin432 L):=Fintype.card_subtype_le _
 have hm:Fintype.card ActualOldNativeCellCoarseMinus432≤Fintype.card (Fin 4):=Fintype.card_subtype_le _
 simp [ActualOldNativeCellSpin432,HistAlias,Fintype.card_fun,Fintype.card_prod,mul_comm] at hp
 simpa using Nat.add_le_add hp hm
theorem actualOldNativeFirstCorrectorTargetCard432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (i:ActualOldNativeSpinCompression432 n m)(d:LiftVector):
 ((Finset.univ:Finset (ActualOldNativeSpinCompression432 n m)).filter
      (fun j=>actualOldNativeFirstCorrectorHit432 L hL hn i j d)).card≤4*L^4+4:=by
 classical
 let S:=((Finset.univ:Finset (ActualOldNativeSpinCompression432 n m)).filter
      (fun j=>actualOldNativeFirstCorrectorHit432 L hL hn i j d))
 have hi:Set.InjOn (fun i:ActualOldNativeSpinCompression432 n m=>actualOldNativeCompressionCellIndex432 L hL i) (S:Set (ActualOldNativeSpinCompression432 n m)):=by
   intro x hx y hy h
   exact actualOldNativeFirstCorrectorTargetInjective432 L hL hn i d
     (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
 exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans
    (by simpa using actualOldNativeFirstCorrectorCellCard432 L)
theorem actualOldNativeFirstCorrectorSourceCard432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (j:ActualOldNativeSpinCompression432 n m)(d:LiftVector):
 ((Finset.univ:Finset (ActualOldNativeSpinCompression432 n m)).filter
      (fun i=>actualOldNativeFirstCorrectorHit432 L hL hn i j d)).card≤4*L^4+4:=by
 classical
 let S:=((Finset.univ:Finset (ActualOldNativeSpinCompression432 n m)).filter
      (fun i=>actualOldNativeFirstCorrectorHit432 L hL hn i j d))
 have hi:Set.InjOn (fun i:ActualOldNativeSpinCompression432 n m=>actualOldNativeCompressionCellIndex432 L hL i) (S:Set (ActualOldNativeSpinCompression432 n m)):=by
   intro x hx y hy h
   exact actualOldNativeFirstCorrectorSourceInjective432 L hL hn j d
     (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
 exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans
    (by simpa using actualOldNativeFirstCorrectorCellCard432 L)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstCorrectorTargetCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstCorrectorSourceCard432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851 Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {n m:ℕ}[NeZero n][NeZero m]
attribute [local instance] Classical.propDecidable
theorem actualOldNativeCorrectorAPNorm432 (cut:NativeSite n)(ls:List (Link n)):
 ‖actualOldNativeCutReadPhase432 cut ls‖=1:=by
 induction ls with
 | nil => simp [actualOldNativeCutReadPhase432]
 | cons e ls ih =>
   simp only [actualOldNativeCutReadPhase432,List.map_cons,List.prod_cons,norm_mul]
   change ‖(if toNativeSite e.1 e.2=cut e.2 then (-1:ℂ) else 1)‖*
     ‖actualOldNativeCutReadPhase432 cut ls‖=1
   rw [ih,mul_one]
   split <;> simp
theorem actualOldNativeCorrectorAdjointEntry432(g:SU2)(c d:Fin 3):
 ‖actualOldNativeAdjointBlock432 g c d‖≤1:=by
 have hh:=congrArg (fun A:Mat3=>Complex.re (A d d)) (adjoint_unitaryL g)
 have hh':∑j:Fin 3,adjColor g j d*adjColor g j d=1:=by
   simpa [adMatrix,Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply,
     Complex.ofReal_mul,Complex.re_sum] using hh
 have hs:(adjColor g c d)^2≤1:=by
   calc
    _≤∑j:Fin 3,adjColor g j d*adjColor g j d:=by
      rw [pow_two]
      exact Finset.single_le_sum (fun j _=>mul_self_nonneg (adjColor g j d)) (Finset.mem_univ c)
    _=1:=hh'
 change ‖((adjColor g c d:ℝ):ℂ)‖≤1
 rw [Complex.norm_real,Real.norm_eq_abs]
 nlinarith [abs_nonneg (adjColor g c d),sq_abs (adjColor g c d)]
theorem actualOldNativeCorrectorOffsetBound432(L:ℕ)(hL:0<L)
    (i:ActualOldNativeSpinCompression432 n m)(μ:Fin 4):
    (actualOldNativeCompressionOffset432 L hL i μ).natAbs≤L/2:=by
 cases i with
 | inr g=>simp [actualOldNativeCompressionOffset432,actualOldNativeCompressionCellIndex432]
 | inl f=>
   unfold actualOldNativeCompressionOffset432 actualOldNativeCompressionCellIndex432 actualOldNativeCellCentered432
   change ((((((coord f.val.1 μ).val+(L-1)/2)%L:ℕ):ℤ))-(((L-1)/2:ℕ):ℤ)).natAbs≤L/2
   have hr:((coord f.val.1 μ).val+(L-1)/2)%L<L:=Nat.mod_lt _ hL
   omega
theorem actualOldNativeCorrectorLiftLength432(L:ℕ)(hL:0<L)
    (i j:ActualOldNativeSpinCompression432 n m)(d:LiftVector):
    (canonicalRoute (actualOldNativeCompressionLift432 L hL i j d)).length≤
       L*((∑μ:Fin 4,(d μ).natAbs)+4):=by
 rw [canonicalRoute_length]
 calc
   _≤∑μ:Fin 4,(L*(d μ).natAbs+L/2+L/2):=by
     apply Finset.sum_le_sum;intro μ _
     unfold actualOldNativeCompressionLift432
     apply (Int.natAbs_sub_le _ _).trans
     apply Nat.add_le_add
     · apply (Int.natAbs_add_le _ _).trans
       rw [Int.natAbs_mul,Int.natAbs_natCast]
       exact Nat.add_le_add_left (actualOldNativeCorrectorOffsetBound432 L hL j μ) _
     · exact actualOldNativeCorrectorOffsetBound432 L hL i μ
   _≤_:=by rw [Nat.mul_add,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum];simp [nsmul_eq_mul];omega
theorem actualOldNativeCorrectorOnePathPrice432{Read:Type}(L:ℕ)(hL:0<L)(hn:n=L*m)
    (ζ:ℂ)(X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ)(ha:0≤a)
    (F:LiftVector→ℝ)(hF:∀d,0≤F d)
    (hA:∀i j:ActualOldNativeCellCompression432 L,∀d,‖actualOldNativeCellResolventFourier432 1 L (by decide) hL ζ d i j‖≤F d)
    (i j:ActualOldNativeSpinCompression432 n m)(d:LiftVector)(c e:Fin 3):
    let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ X cut readF a
    ‖A.coeff i j d c e‖*A.weight i j d≤
      if actualOldNativeFirstCorrectorHit432 L hL hn i j d then
        F d*Real.exp (a*(L:ℝ)*((∑μ:Fin 4,((d μ).natAbs:ℝ))+4)) else 0:=by
 classical
 let x:=actualOldNativeCompressionFineSite432 L hL hn i
 let route:=canonicalRoute (actualOldNativeCompressionLift432 L hL i j d)
 have hl:route.length≤L*((∑μ:Fin 4,(d μ).natAbs)+4):=actualOldNativeCorrectorLiftLength432 L hL i j d
 have hl':(route.length:ℝ)≤(L:ℝ)*((∑μ:Fin 4,((d μ).natAbs:ℝ))+4):=by exact_mod_cast hl
 dsimp only [actualOldNativeCompressionCorrector432,actualOldNativeFirstCorrectorHit432]
 by_cases h:endSigned x route=actualOldNativeCompressionFineSite432 L hL hn j
 · rw [if_pos h,if_pos h]
   change ‖(actualOldNativeCellResolventFourier432 1 L (by decide) hL ζ d
      (actualOldNativeCompressionCellIndex432 L hL i) (actualOldNativeCompressionCellIndex432 L hL j)*
      actualOldNativeCutReadPhase432 cut (actualRouteReads x route))*
      actualOldNativeAdjointBlock432 (signedTransport X x route) c e‖*Real.exp (a*route.length)≤_
   rw [norm_mul,norm_mul,actualOldNativeCorrectorAPNorm432,mul_one]
   apply mul_le_mul
   · exact (mul_le_mul_of_nonneg_left (actualOldNativeCorrectorAdjointEntry432 _ c e) (norm_nonneg _)).trans (by simpa using hA _ _ d)
   · apply Real.exp_le_exp.mpr
     exact (mul_le_mul_of_nonneg_left hl' ha).trans_eq (by ring)
   · positivity
   · exact hF d
 · rw [if_neg h,if_neg h]
   simp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectorOnePathPrice432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
attribute [local instance] Classical.propDecidable
theorem actualOldNativeFirstCorrectorCompletePrice432{Read:Type}(L:ℕ)(hL:0<L)(hn:n=L*m)
    (ζ:ℂ)(X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ)(ha:0≤a)
    (F:LiftVector→ℝ)(hF:∀d,0≤F d)
    (hA:∀i j:ActualOldNativeCellCompression432 L,∀d,‖actualOldNativeCellResolventFourier432 1 L (by decide) hL ζ d i j‖≤F d)
    (B:ℝ)(hS:Summable (fun d:LiftVector=>F d*Real.exp (a*L*((∑μ:Fin 4,((d μ).natAbs:ℝ))+4))))
    (hB:(∑'d:LiftVector,F d*Real.exp (a*L*((∑μ:Fin 4,((d μ).natAbs:ℝ))+4)))≤B)
    (x:ActualOldNativeSpinCompression432 n m)(c e:Fin 3):
    let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ X cut readF a
    (Summable (fun d:LiftVector=>∑j:ActualOldNativeSpinCompression432 n m,‖A.coeff x j d c e‖*A.weight x j d) ∧
      (∑'d:LiftVector,∑j:ActualOldNativeSpinCompression432 n m,‖A.coeff x j d c e‖*A.weight x j d)≤(4*(L:ℝ)^4+4)*B) ∧
    (Summable (fun d:LiftVector=>∑i:ActualOldNativeSpinCompression432 n m,‖A.coeff i x d c e‖*A.weight i x d) ∧
      (∑'d:LiftVector,∑i:ActualOldNativeSpinCompression432 n m,‖A.coeff i x d c e‖*A.weight i x d)≤(4*(L:ℝ)^4+4)*B):=by
  classical
  let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ X cut readF a
  let I:=ActualOldNativeSpinCompression432 n m
  let P:=fun d:LiftVector=>F d*Real.exp (a*L*((∑μ:Fin 4,((d μ).natAbs:ℝ))+4))
  let C:ℝ:=4*(L:ℝ)^4+4
  have hP(d:LiftVector):0≤P d:=mul_nonneg (hF d) (Real.exp_pos _).le
  have hSS:=hS.mul_left C
  constructor
  · have h0(d:LiftVector):0≤∑j:I,‖A.coeff x j d c e‖*A.weight x j d:=
      Finset.sum_nonneg (fun j _=>mul_nonneg (norm_nonneg _) (A.weight_nonneg x j d))
    have hb(d:LiftVector):(∑j:I,‖A.coeff x j d c e‖*A.weight x j d)≤C*P d:=by
      calc
        _≤∑j:I,if actualOldNativeFirstCorrectorHit432 L hL hn x j d then P d else 0:=
          Finset.sum_le_sum (fun j _=>actualOldNativeCorrectorOnePathPrice432 L hL hn ζ X cut readF a ha F hF hA x j d c e)
        _=(((Finset.univ:Finset I).filter (fun j=>actualOldNativeFirstCorrectorHit432 L hL hn x j d)).card:ℝ)*P d:=by
          rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        _≤_:=mul_le_mul_of_nonneg_right (by unfold C;exact_mod_cast actualOldNativeFirstCorrectorTargetCard432 L hL hn x d) (hP d)
    have ht:=Summable.of_nonneg_of_le h0 hb hSS
    refine ⟨ht,(ht.tsum_le_tsum hb hSS).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  · have h0(d:LiftVector):0≤∑i:I,‖A.coeff i x d c e‖*A.weight i x d:=
      Finset.sum_nonneg (fun i _=>mul_nonneg (norm_nonneg _) (A.weight_nonneg i x d))
    have hb(d:LiftVector):(∑i:I,‖A.coeff i x d c e‖*A.weight i x d)≤C*P d:=by
      calc
        _≤∑i:I,if actualOldNativeFirstCorrectorHit432 L hL hn i x d then P d else 0:=
          Finset.sum_le_sum (fun i _=>actualOldNativeCorrectorOnePathPrice432 L hL hn ζ X cut readF a ha F hF hA i x d c e)
        _=(((Finset.univ:Finset I).filter (fun i=>actualOldNativeFirstCorrectorHit432 L hL hn i x d)).card:ℝ)*P d:=by
          rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        _≤_:=mul_le_mul_of_nonneg_right (by unfold C;exact_mod_cast actualOldNativeFirstCorrectorSourceCard432 L hL hn x d) (hP d)
    have ht:=Summable.of_nonneg_of_le h0 hb hSS
    refine ⟨ht,(ht.tsum_le_tsum hb hSS).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstCorrectorCompletePrice432
