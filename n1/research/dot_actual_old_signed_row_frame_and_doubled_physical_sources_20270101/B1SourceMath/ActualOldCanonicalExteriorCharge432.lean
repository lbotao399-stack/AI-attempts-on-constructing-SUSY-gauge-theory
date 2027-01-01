import ActualOldActualWickTotalParity432
import Mathlib.Data.ZMod.Basic

/-! True canonical exterior coefficient Z/4 charge (not
degree parity). Signed creator/remover labels grade ±1;
all scalar multipliers preserve the grade, actual wedge
products add it with true nonzero basis support.
Source-only. -/
namespace XuGap.ActualExteriorCoefficientRead851
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851
  Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {O:Type}[LinearOrder O][Fintype O]
local notation "Ext"=>ExteriorAlgebra ℂ (O→₀ℂ)

def actualOldExteriorCharge432(ch:O→ZMod 4)(q:ZMod 4)(F:Ext):Prop:=
  ∀A:Finset O,actualOutputCoefficient A F≠0→∑i∈A,ch i=q

theorem actualOldCanonicalBasisProductCharge432(ch:O→ZMod 4)(A B C:Finset O)
    (h:actualOutputCoefficient C ((actualOutputBasis (O:=O)) A*actualOutputBasis B)≠0):
    (∑i∈C,ch i)=(∑i∈A,ch i)+(∑i∈B,ch i):=by
  classical
  have hA:actualOutputBasis (O:=O) A=openProduct (signedBasis O) A.sort:=by
    simpa using actualSortedOpenBasis A.sort (Finset.sortedLT_sort A)
  have hB:actualOutputBasis (O:=O) B=openProduct (signedBasis O) B.sort:=by
    simpa using actualSortedOpenBasis B.sort (Finset.sortedLT_sort B)
  rw [hA,hB] at h
  have hw:openProduct (signedBasis O) A.sort*openProduct (signedBasis O) B.sort=
      openProduct (signedBasis O) (A.sort++B.sort):=by
    simp only [actualOpenProductList,List.map_append,List.prod_append]
  rw [hw,actualCanonicalCoefficient] at h
  cases hp:actualCanonicalOpen (A.sort++B.sort) with
  | none=>simp [hp] at h
  | some p=>
    rcases p with ⟨s,w⟩
    have he:w.toFinset=C:=by
      by_contra hn
      simp [hp,hn] at h
    have hData:=actualCanonicalOpenData _ _ _ hp
    have hn:w.Nodup:=(hData.2.2.imp (fun _ _ hh=>ne_of_lt hh)).nodup
    have hOld:(A.sort++B.sort).Nodup:=hData.2.1.nodup_iff.mp hn
    have hAB:Disjoint A B:=by
      rw [Finset.disjoint_left]
      intro i hi hj
      exact (List.nodup_append.mp hOld).2.2 i (by simpa using hi) i
        (by simpa using hj) rfl
    have hC:C=A∪B:=by
      rw [←he]
      ext i
      have hh:=hData.2.1.mem_iff (a:=i)
      simpa [List.mem_append] using hh
    rw [hC,Finset.sum_union hAB]

theorem actualOldExteriorChargeMul432(ch:O→ZMod 4)(p q:ZMod 4)(F G:Ext)
    (hF:actualOldExteriorCharge432 ch p F)(hG:actualOldExteriorCharge432 ch q G):
    actualOldExteriorCharge432 ch (p+q) (F*G):=by
  intro C hC
  by_contra hpar
  apply hC
  rw [actualExteriorProductCoefficient]
  apply Finset.sum_eq_zero
  intro A _
  apply Finset.sum_eq_zero
  intro B _
  by_cases ha:actualOutputCoefficient A F=0
  · simp [ha]
  by_cases hb:actualOutputCoefficient B G=0
  · simp [hb]
  have hzero:actualOutputCoefficient C
      ((actualOutputBasis (O:=O)) A*actualOutputBasis B)=0:=by
    by_contra hn
    apply hpar
    rw [actualOldCanonicalBasisProductCharge432 ch A B C hn,hF A ha,hG B hb]
  simp [hzero]

theorem actualOldExteriorChargeZero432(ch:O→ZMod 4)(q:ZMod 4):
    actualOldExteriorCharge432 ch q (0:Ext):=by
  intro A hn;simp at hn

theorem actualOldExteriorChargeSmul432(ch:O→ZMod 4)(q:ZMod 4)(c:ℂ)(F:Ext)
    (h:actualOldExteriorCharge432 ch q F):
    actualOldExteriorCharge432 ch q (c•F):=by
  intro A hn
  apply h A
  intro hz
  exact hn (by simp [hz])

theorem actualOldExteriorChargeSum432{I:Type}[Fintype I](ch:O→ZMod 4)(q:ZMod 4)(F:I→Ext)
    (h:∀i,actualOldExteriorCharge432 ch q (F i)):
    actualOldExteriorCharge432 ch q (∑i,F i):=by
  intro A hn
  by_contra hq
  apply hn
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_contra he
  exact hq (h i A he)

theorem actualOldExteriorChargeBasis432(ch:O→ZMod 4)(A:Finset O):
    actualOldExteriorCharge432 ch (∑i∈A,ch i) ((actualOutputBasis (O:=O)) A):=by
  intro B hB
  have h:B=A:=by
    by_contra hn
    apply hB
    simp [actualOutputCoefficient,Module.Basis.coord_apply,hn]
  simp [h]

theorem actualOldExteriorChargeOne432(ch:O→ZMod 4):
    actualOldExteriorCharge432 ch 0 (1:Ext):=by
  have he:actualOutputBasis (O:=O) ∅=(1:Ext):=by
    simpa [openProduct] using actualSortedOpenBasis (O:=O) [] (by simp)
  rw [←he]
  simpa using actualOldExteriorChargeBasis432 ch (∅:Finset O)

end
end XuGap.ActualExteriorCoefficientRead851
