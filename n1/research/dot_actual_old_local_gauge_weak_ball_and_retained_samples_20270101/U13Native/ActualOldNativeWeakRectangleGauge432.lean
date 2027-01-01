import ActualOldNativeAxialEdgeWeakFromPlaquettes432
import ActualOldNativeCenteredRootReadUnified432

/-! Explicit proof-only axial gauge on a true lifted rectangle.
All digits are in [0,P], P<n; the lower root and native
canonical ordered route once determine the common gauge.
No periodic shortcut or global small field. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualOldNativeWeakSiteCoordInj432(x y:Site n)
    (h:∀i,actualA0OriginalNativeSiteCoord432 x i=actualA0OriginalNativeSiteCoord432 y i):x=y:=by
  rw [←actualA0OriginalNativeSiteCoordInv432 x,←actualA0OriginalNativeSiteCoordInv432 y,funext h]

abbrev ActualOldNativeWeakRectangleDigits432(P:ℕ):=Fin 4→Fin (P+1)

def actualOldNativeWeakRectangleRoute432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P):List Step:=
  canonicalRoute (fun i=>(a i).val)

def actualOldNativeWeakRectangleSite432(P:ℕ)(root:Site n)(a:ActualOldNativeWeakRectangleDigits432 P):Site n:=
  endSigned root (actualOldNativeWeakRectangleRoute432 P a)

theorem actualOldNativeWeakRectangleSiteInj432(P:ℕ)(hP:P<n)(root:Site n):
    Function.Injective (actualOldNativeWeakRectangleSite432 P root):=by
  intro a b h
  funext i
  apply Fin.ext
  have hh:=congrArg (fun x=>actualA0OriginalNativeSiteCoord432 x i) h
  simp only [actualOldNativeWeakRectangleSite432,actualOldNativeWeakRectangleRoute432,
    actualA0OriginalNativeSignedEndCoord432,canonicalRoute_net,Int.cast_natCast,add_left_cancel_iff] at hh
  have he:=congrArg ZMod.val hh
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (show (a i).val<n by omega),
    Nat.mod_eq_of_lt (show (b i).val<n by omega)] using he

def actualOldNativeWeakRectangleGauge432(P:ℕ)(root:Site n)(U:Config n)(x:Site n):SU2:=
  if h:∃a:ActualOldNativeWeakRectangleDigits432 P,actualOldNativeWeakRectangleSite432 P root a=x
  then signedTransport U root (actualOldNativeWeakRectangleRoute432 P (Classical.choose h)) else 1

theorem actualOldNativeWeakRectangleGaugeAt432(P:ℕ)(hP:P<n)(root:Site n)(U:Config n)
    (a:ActualOldNativeWeakRectangleDigits432 P):
    actualOldNativeWeakRectangleGauge432 P root U (actualOldNativeWeakRectangleSite432 P root a)=
    signedTransport U root (actualOldNativeWeakRectangleRoute432 P a):=by
  unfold actualOldNativeWeakRectangleGauge432
  have h:∃b:ActualOldNativeWeakRectangleDigits432 P,actualOldNativeWeakRectangleSite432 P root b=
    actualOldNativeWeakRectangleSite432 P root a:=⟨a,rfl⟩
  rw [dif_pos h]
  rw [actualOldNativeWeakRectangleSiteInj432 P hP root (Classical.choose_spec h)]

def actualOldNativeWeakAxialPrefix432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4):List Step:=
  if j=0 then axisRoute 0 (a 0).val else if j=1 then
    axisRoute 0 (a 0).val++axisRoute 1 (a 1).val else if j=2 then
    axisRoute 0 (a 0).val++axisRoute 1 (a 1).val++axisRoute 2 (a 2).val else
    actualOldNativeWeakRectangleRoute432 P a

def actualOldNativeWeakAxialSuffix432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4):List (Fin 4):=
  if j=0 then List.replicate (a 1).val 1++List.replicate (a 2).val 2++List.replicate (a 3).val 3
  else if j=1 then List.replicate (a 2).val 2++List.replicate (a 3).val 3
  else if j=2 then List.replicate (a 3).val 3 else []

def actualOldNativeWeakRectangleAdvanceDigit432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)
    (j:Fin 4)(hj:(a j).val<P):ActualOldNativeWeakRectangleDigits432 P:=
  fun i=>if i=j then ⟨(a j).val+1,by omega⟩ else a i

theorem actualOldNativeWeakAxialSuffixLength432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4):
    (actualOldNativeWeakAxialSuffix432 P a j).length≤3*P:=by
  fin_cases j <;> simp [actualOldNativeWeakAxialSuffix432] <;> omega

@[simp] theorem actualOldNativeWeakAxisRouteNat432(j:Fin 4)(k:ℕ):
    axisRoute j (k:ℤ)=List.replicate k (.inl j):=by
  have h:¬(k:ℤ)<0:=by omega
  simp [axisRoute,h]

@[simp] theorem actualOldNativeWeakAxisRouteNatSucc432(j:Fin 4)(k:ℕ):
    axisRoute j ((k:ℤ)+1)=List.replicate k (.inl j)++[.inl j]:=by
  calc
    _=axisRoute j ((k+1:ℕ):ℤ):=by rw [Int.natCast_succ]
    _=List.replicate (k+1) (.inl j):=actualOldNativeWeakAxisRouteNat432 j (k+1)
    _=_:=List.replicate_succ'

theorem actualOldNativeWeakAxialRouteSplit432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4):
    actualOldNativeWeakRectangleRoute432 P a=
    actualOldNativeWeakAxialPrefix432 P a j++(actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl:=by
  fin_cases j <;> simp [actualOldNativeWeakRectangleRoute432,actualOldNativeWeakAxialPrefix432,
    actualOldNativeWeakAxialSuffix432,canonicalRoute,actualOldNativeWeakAxisRouteNat432,List.map_append,List.map_replicate,List.append_assoc]

theorem actualOldNativeWeakAxialRouteAdvance432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)
    (j:Fin 4)(hj:(a j).val<P):
    actualOldNativeWeakRectangleRoute432 P (actualOldNativeWeakRectangleAdvanceDigit432 P a j hj)=
    actualOldNativeWeakAxialPrefix432 P a j++(.inl j)::(actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl:=by
  fin_cases j <;> simp [actualOldNativeWeakRectangleRoute432,actualOldNativeWeakRectangleAdvanceDigit432,
    actualOldNativeWeakAxialPrefix432,actualOldNativeWeakAxialSuffix432,canonicalRoute,
    actualOldNativeWeakAxisRouteNatSucc432,actualOldNativeWeakAxisRouteNat432,
    List.map_append,List.map_replicate,List.append_assoc,List.replicate_succ']

theorem actualOldNativeWeakRectangleAdvanceSite432(P:ℕ)(root:Site n)(a:ActualOldNativeWeakRectangleDigits432 P)
    (j:Fin 4)(hj:(a j).val<P):
    actualOldNativeWeakRectangleSite432 P root (actualOldNativeWeakRectangleAdvanceDigit432 P a j hj)=
      advance (actualOldNativeWeakRectangleSite432 P root a) j:=by
  apply actualOldNativeWeakSiteCoordInj432
  intro i
  rw [show advance (actualOldNativeWeakRectangleSite432 P root a) j=stepEnd (actualOldNativeWeakRectangleSite432 P root a) (.inl j) from rfl,actualA0OriginalNativeStepCoord432]
  simp only [actualOldNativeWeakRectangleSite432,actualOldNativeWeakRectangleRoute432,
    actualA0OriginalNativeSignedEndCoord432,canonicalRoute_net,actualOldNativeWeakRectangleAdvanceDigit432]
  have hs:signedNet ([.inl j]:List Step) i=if i=j then 1 else 0:=by
    by_cases h:i=j
    · subst i
      simp [signedNet,List.count_cons]
    · simp [signedNet,List.count_cons,h,Ne.symm h,beq_iff_eq]
  rw [hs]
  by_cases h:i=j <;> simp [h,Int.cast_add,add_assoc]

theorem actualOldNativeWeakRectangleGaugeEdge432(P:ℕ)(hP:P<n)(root:Site n)(U:Config n)
    (a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4)(hj:(a j).val<P)
    (T:ℝ)(hT:0≤T)
    (hLocalSquares:∀e∈actualRouteReads (endSigned root (actualOldNativeWeakAxialPrefix432 P a j))
        ((actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl),∀i:Fin 4,
      chord (plaquetteGroup U e.1 j i)≤T):
    chord (actualOldLocalGaugeField432 (actualOldNativeWeakRectangleGauge432 P root U) U
      (actualOldNativeWeakRectangleSite432 P root a,j))≤6*T*P:=by
  let g:=actualOldNativeWeakRectangleGauge432 P root U
  have hx:endSigned root (actualOldNativeWeakAxialPrefix432 P a j++
      (actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl)=actualOldNativeWeakRectangleSite432 P root a:=by
    rw [←actualOldNativeWeakAxialRouteSplit432]
    rfl
  have hg:g (actualOldNativeWeakRectangleSite432 P root a)=signedTransport U root
      (actualOldNativeWeakAxialPrefix432 P a j++(actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl):=by
    rw [←actualOldNativeWeakAxialRouteSplit432]
    exact actualOldNativeWeakRectangleGaugeAt432 P hP root U a
  have hg':g (advance (actualOldNativeWeakRectangleSite432 P root a) j)=signedTransport U root
      (actualOldNativeWeakAxialPrefix432 P a j++(.inl j)::(actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl):=by
    rw [←actualOldNativeWeakRectangleAdvanceSite432 P root a j hj,
      ←actualOldNativeWeakAxialRouteAdvance432 P a j hj]
    exact actualOldNativeWeakRectangleGaugeAt432 P hP root U _
  exact (actualOldNativeAxialEdgeWeakFromPlaquettes432 U g root _ j _ _ hx hg hg' T hT hLocalSquares).trans
    (by have hh:=actualOldNativeWeakAxialSuffixLength432 P a j
        nlinarith only [mul_le_mul_of_nonneg_left (show ((actualOldNativeWeakAxialSuffix432 P a j).length:ℝ)≤3*P by exact_mod_cast hh) (show 0≤2*T by positivity)])

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakRectangleGaugeEdge432
