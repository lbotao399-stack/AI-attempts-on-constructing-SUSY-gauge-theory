import n1.research.u07_literal_observer_mass_20270102.ActualOldNativeRawTagWeightCore432
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Namespace-isolated literal original finite T0 offset
geometry and image-subtype bond decoder, retaining the
original finite push weight. Actual original definitions
extracted unchanged; no physical route/support or selected
germ claim from this finite leaf. -/
namespace U07ActualLiteralBondTagCore
open XuGap
open scoped BigOperators
noncomputable section
abbrev LiftVector := Fin 4→ℤ
abbrev ActualFirstVariableOffsetChoice (L m:ℕ):=Fin m→Fin 4→Fin L
abbrev ActualFirstVariablePathChoice (L m:ℕ):=
  ActualFirstVariableOffsetChoice L m×Equiv.Perm (Fin 4)

def actualFirstVariableOffset (L m:ℕ)
    (d:ActualFirstVariableOffsetChoice L m):Fin 4→ℤ:=
  fun i=>∑j:Fin m, (((d j i).val:ℤ)-(((L-1)/2:ℕ):ℤ))

def actualOldNativeT0Radius432 (L J:ℕ):ℕ:=(J+3)*L
abbrev ActualOldNativeT0Label432 (L J:ℕ):Type:=Fin 4→Fin (2*actualOldNativeT0Radius432 L J+1)
def actualOldNativeT0Lift432 (L J:ℕ)(u:ActualOldNativeT0Label432 L J):LiftVector:=
  fun k=>((u k).val:ℤ)-(actualOldNativeT0Radius432 L J:ℤ)
def actualOldNativeT0Root432 (L J:ℕ):ActualOldNativeT0Label432 L J:=
  fun _=>⟨actualOldNativeT0Radius432 L J,by omega⟩
theorem actualOldNativeT0RootLift432 (L J:ℕ):
    actualOldNativeT0Lift432 L J (actualOldNativeT0Root432 L J)=0:=by
  funext k;simp [actualOldNativeT0Lift432,actualOldNativeT0Root432]
theorem actualOldNativeT0LiftBounds432 (L J:ℕ)(u:ActualOldNativeT0Label432 L J)(k:Fin 4):
    |actualOldNativeT0Lift432 L J u k|≤(actualOldNativeT0Radius432 L J:ℤ):=by
  have h:=(u k).isLt
  unfold actualOldNativeT0Lift432
  apply abs_le.mpr
  omega
theorem actualOldNativeT0LiftInjective432 (L J:ℕ):
    Function.Injective (actualOldNativeT0Lift432 L J):=by
  intro u v h
  funext k;apply Fin.ext
  have he:=congrFun h k
  unfold actualOldNativeT0Lift432 at he
  omega
def actualOldNativeT0LabelOfLift432 (L J:ℕ)(z:LiftVector)
    (hz:∀k,|z k|≤(actualOldNativeT0Radius432 L J:ℤ)):ActualOldNativeT0Label432 L J:=
  fun k=>⟨(z k+(actualOldNativeT0Radius432 L J:ℤ)).toNat,by
    have h:=abs_le.mp (hz k);omega⟩
theorem actualOldNativeT0LabelOfLiftEq432 (L J:ℕ)(z:LiftVector)
    (hz:∀k,|z k|≤(actualOldNativeT0Radius432 L J:ℤ)):
    actualOldNativeT0Lift432 L J (actualOldNativeT0LabelOfLift432 L J z hz)=z:=by
  funext k
  unfold actualOldNativeT0Lift432 actualOldNativeT0LabelOfLift432
  have h:=abs_le.mp (hz k)
  change (↑((z k+(actualOldNativeT0Radius432 L J:ℤ)).toNat):ℤ)-_=z k
  rw [Int.toNat_of_nonneg (by omega)]
  omega
theorem actualOldNativeT0DrawBound432 (L J:ℕ)(d:ActualFirstVariableOffsetChoice L J)(k:Fin 4):
    |actualFirstVariableOffset L J d k|≤(actualOldNativeT0Radius432 L J:ℤ):=by
  have hs(j:Fin J):
      |((d j k).val:ℤ)-(((L-1)/2:ℕ):ℤ)|≤(L:ℤ):=by
    have hj:=(d j k).isLt
    apply abs_le.mpr
    omega
  unfold actualFirstVariableOffset
  calc
    _≤∑j:Fin J,|((d j k).val:ℤ)-(((L-1)/2:ℕ):ℤ)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j:Fin J,(L:ℤ):=Finset.sum_le_sum fun j _=>hs j
    _=(J:ℤ)*(L:ℤ):=by simp
    _≤_:=by
      unfold actualOldNativeT0Radius432
      push_cast
      nlinarith [show 0≤(L:ℤ) by positivity]
def actualOldNativeT0Member432 (L J:ℕ)(d:ActualFirstVariableOffsetChoice L J):
    ActualOldNativeT0Label432 L J:=
  actualOldNativeT0LabelOfLift432 L J _ (actualOldNativeT0DrawBound432 L J d)
theorem actualOldNativeT0MemberLift432 (L J:ℕ)(d:ActualFirstVariableOffsetChoice L J):
    actualOldNativeT0Lift432 L J (actualOldNativeT0Member432 L J d)=actualFirstVariableOffset L J d:=
  actualOldNativeT0LabelOfLiftEq432 L J _ _
abbrev ActualOldNativeT0BondTag432(L J:ℕ):Type:=
  {u:ActualOldNativeT0Label432 L J//∃d:ActualFirstVariableOffsetChoice L J,
      actualOldNativeT0Member432 L J d=u}

noncomputable instance actualOldNativeT0BondTagFintype432(L J:ℕ):
    Fintype (ActualOldNativeT0BondTag432 L J):=Fintype.ofFinite _

def actualOldNativeT0BondDecode432(L J:ℕ)(d:ActualFirstVariableOffsetChoice L J):
    ActualOldNativeT0BondTag432 L J:=⟨actualOldNativeT0Member432 L J d,⟨d,rfl⟩⟩

theorem actualOldNativeT0BondDecodeSurj432(L J:ℕ):
    Function.Surjective (actualOldNativeT0BondDecode432 L J):=by
  intro t
  obtain ⟨d,hd⟩:=t.property
  exact ⟨d,Subtype.ext hd⟩

theorem actualOldNativeT0BondTagNonempty432(L J:ℕ)(hL:0<L):
    Nonempty (ActualOldNativeT0BondTag432 L J):=
  ⟨actualOldNativeT0BondDecode432 L J (fun _ _=>⟨0,hL⟩)⟩

theorem actualOldNativeT0BondDecodeMember432(L J:ℕ)(d:ActualFirstVariableOffsetChoice L J):
    (actualOldNativeT0BondDecode432 L J d).val=actualOldNativeT0Member432 L J d:=rfl

theorem actualOldNativeT0BondTagLift432 (L J:ℕ)(t:ActualOldNativeT0BondTag432 L J):
    ∃d:ActualFirstVariableOffsetChoice L J,
      actualOldNativeT0Lift432 L J t.val=actualFirstVariableOffset L J d:=by
  obtain ⟨d,hd⟩:=t.property
  exact ⟨d,hd ▸ actualOldNativeT0MemberLift432 L J d⟩

theorem actualOldNativeT0BondWeightPositive432(L J:ℕ)(hL:0<L)(t:ActualOldNativeT0BondTag432 L J):
    0<actualOldBoxPushWeight432 (actualOldNativeT0BondDecode432 L J) t:=by
  classical
  letI : Nonempty (ActualFirstVariableOffsetChoice L J):=⟨fun _ _=>⟨0,hL⟩⟩
  obtain ⟨d,hd⟩:=actualOldNativeT0BondDecodeSurj432 L J t
  let f:ActualFirstVariableOffsetChoice L J→ℝ:=fun c=>
    @ite ℝ (actualOldNativeT0BondDecode432 L J c=t)
      (Classical.propDecidable _) (actualOldUniformReference432 (ActualFirstVariableOffsetChoice L J) c) 0
  change 0<∑c,f c
  have hterm:0<actualOldUniformReference432 (ActualFirstVariableOffsetChoice L J) d:=by
    unfold actualOldUniformReference432
    positivity
  have hle:f d≤∑c,f c:=Finset.single_le_sum (f:=f) (s:=Finset.univ) (fun c _=>by
    dsimp [f]
    split
    · exact actualOldUniformReferenceNonneg432 _ _
    · exact le_rfl) (Finset.mem_univ d)
  have he:f d=actualOldUniformReference432 (ActualFirstVariableOffsetChoice L J) d:=by
    dsimp [f];rw [if_pos hd]
  rw [he] at hle
  exact hterm.trans_le hle

theorem actualOldNativeT0BondWeightUnit432(L J:ℕ)(hL:0<L):
    ∑t:ActualOldNativeT0BondTag432 L J,actualOldBoxPushWeight432 (actualOldNativeT0BondDecode432 L J) t=1:=by
  letI : Nonempty (ActualFirstVariableOffsetChoice L J):=⟨fun _ _=>⟨0,hL⟩⟩
  exact actualOldBoxPushWeightUnit432 _


end
end U07ActualLiteralBondTagCore
#print axioms U07ActualLiteralBondTagCore.actualOldNativeT0RootLift432
#print axioms U07ActualLiteralBondTagCore.actualOldNativeT0LiftBounds432
#print axioms U07ActualLiteralBondTagCore.actualOldNativeT0LiftInjective432
#print axioms U07ActualLiteralBondTagCore.actualOldNativeT0LabelOfLiftEq432
#print axioms U07ActualLiteralBondTagCore.actualOldNativeT0DrawBound432
#print axioms U07ActualLiteralBondTagCore.actualOldNativeT0MemberLift432
#print axioms U07ActualLiteralBondTagCore.actualOldNativeT0BondDecodeSurj432
#print axioms U07ActualLiteralBondTagCore.actualOldNativeT0BondDecodeMember432
#print axioms U07ActualLiteralBondTagCore.actualOldNativeT0BondTagLift432
#print axioms U07ActualLiteralBondTagCore.actualOldNativeT0BondWeightPositive432
#print axioms U07ActualLiteralBondTagCore.actualOldNativeT0BondWeightUnit432
