import Step05ActualNativeFineRowPhysicalLimits432
import Step05ActualNativeFineLinear432
import Step05ActualNativeEllPolarizedLiteral432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ+}
local instance linearPolarN:NeZero N.val:=⟨N.ne_zero⟩
theorem rawTopNativeLinearPolarOne432(P:RawTopPhysicalPotential432 N.val→ₗ[ℝ]ℝ)(A:Fin 1→RawTopPhysicalPotential432 N.val):
    rawTopNativePhysicalPolarized432 P A=P (A 0):=by
  classical
  have he:(Finset.univ:Finset (Finset (Fin 1)))={∅,Finset.univ}:=by decide
  unfold rawTopNativePhysicalPolarized432
  rw [he]
  simp only [Finset.sum_insert (by decide:∅∉({Finset.univ}:Finset (Finset (Fin 1)))),Finset.sum_singleton,Finset.card_empty,Finset.card_univ,Fintype.card_fin,Nat.sub_zero,Nat.sub_self,pow_zero,pow_one,Finset.sum_empty,Fin.sum_univ_one]
  have hz:(fun (_:Link N.val) (_:Fin 3)=>(0:ℝ))=0:=rfl
  rw [hz,map_zero]
  norm_num

theorem rawTopNativeFineFRowOneRead432(a:HistTwo)(c:Fin 3)(x:Site N.val)(q:RawTopNativePhysicalJetSlot432 N.val):
    rawTopNativeFineFRowTensor432 1 a c x (fun _=>q)=rawTopNativeFineLinearF432 N (x,a,c) (rawTopNativePhysicalJetBasis432 q):=by
  change rawTopNativePhysicalPolarized432 (rawTopNativeFineLinearF432 N (x,a,c)) (fun _=>rawTopNativePhysicalJetBasis432 q)=_
  exact rawTopNativeLinearPolarOne432 _ _

theorem rawTopNativeFineERowOneRead432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (a:HistTwo)(c:Fin 3)(x:Site N.val)(q:RawTopNativePhysicalJetSlot432 N.val)
    (hcap:∀b:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z a b|)):
    rawTopNativeFineERowTensor432 1 steps row a c x (fun _=>q)=
      rawTopNativeFineLinearE432 N steps row (x,a,c) hcap (rawTopNativePhysicalJetBasis432 q):=by
  rw [rawTopNativeFineERowTensor432,←rawTopNativeEllPolarTensorLiteral432 N J steps hA hJ κmin hmin hκ row hRow (x,a,c) (fun _:Fin 1=>q)]
  change rawTopNativePhysicalPolarized432 (rawTopNativeFineLinearE432 N steps row (x,a,c) hcap) (fun _=>rawTopNativePhysicalJetBasis432 q)=_
  exact rawTopNativeLinearPolarOne432 _ _
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineFRowOneRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineERowOneRead432
