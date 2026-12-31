import OriginalActualRepairInstructionOrbit851
import Mathlib.Tactic

/-! Actual original Repair1 proof of nearby-distinct record colors.
Uses the complete physical displacement records and scaled auxiliary
group-valued records. Equal orbit class would supply the two literal
record equations, which contradict properness or the free mark
action. No assumed nearby-distinctness or independent site colors. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section

theorem actualScaledOrbitBound (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(t x:Index)(r:ℤ)(hr:0≤r)
    (h:∀j,|increment (signedAxis p e) t x 0 j|≤r)(k:ℕ)(j:Fin 4):
    |scaledOrbitPoint (signedAxis p e) t x k j-(k:ℤ)*x j|≤(k:ℤ)^2*r:=by
  unfold scaledOrbitPoint
  rw [Finset.sum_apply]
  have he:(∑ i∈Finset.range k,affOrbit (signedAxis p e) t x i j)-(k:ℤ)*x j=
      ∑ i∈Finset.range k,(affOrbit (signedAxis p e) t x i j-x j):=by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [he]
  calc
    _≤∑ i∈Finset.range k,|affOrbit (signedAxis p e) t x i j-x j|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ i∈Finset.range k,(k:ℤ)*r:=by
      apply Finset.sum_le_sum;intro i hi
      apply (actualOrbitBound p e t x r h i j).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi).le) hr
    _=_:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring

theorem affOrbitIdentity (A:Index→+Index)(hId:∀v,A v=v)(t x:Index)(k:ℕ):
    affOrbit A t x k=x+k•t:=by
  induction k with
  | zero=>simp [affOrbit]
  | succ k ih=>rw [affOrbit,hId,ih,succ_nsmul];abel

theorem actualNearbyDistinct {G:Type}[Group G]
    (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(g:G)(t x:Index)(r:ℤ)(h:ℕ)
    (hr:0≤r)(hh:0<h)
    (hstep:∀j,|increment (signedAxis p e) t x 0 j|≤r)
    (hnonzero:increment (signedAxis p e) t x 0≠0)
    (horder:linOrbit (signedAxis p e) (increment (signedAxis p e) t x 0) h=
      increment (signedAxis p e) t x 0)
    (hId:g=1→∀v,signedAxis p e v=v)
    (color:Index→Index→Fin 4)(aux:Index→G)
    (hProper:∀v z,v≠0→(∀j,|v j|≤(h:ℤ)*r)→color v z≠color v (z+v))
    (hColor:∀z v,(∀j,|(z-x) j|≤(h:ℤ)*r)→(∀j,|v j|≤(h:ℤ)*r)→v≠0→
      color v z=color (signedAxis p e v) (signedAxis p e z+t))
    (hAux:∀z,(∀j,|z j-(h:ℤ)*x j|≤(h:ℤ)^2*r)→
      aux (signedAxis p e z+h•t)=g*aux z):False:=by
  let A:=signedAxis p e
  let v:=affOrbit A t x h-x
  have hAv:A v=v:=actualInvariantDisplacement A t x h horder
  have hvbound:∀j,|v j|≤(h:ℤ)*r:=actualOrbitBound p e t x r hstep h
  by_cases hv:v=0
  · have hclose:affOrbit A t x h=x:=sub_eq_zero.mp hv
    let z:=scaledOrbitPoint A t x h
    have hz:A z+h•t=z:=actualAuxOrbitFixed A t x h hclose
    have hzb:∀j,|z j-(h:ℤ)*x j|≤(h:ℤ)^2*r:=actualScaledOrbitBound p e t x r hr hstep h
    have hmark:=hAux z hzb
    change aux (A z+h•t)=g*aux z at hmark
    rw [hz] at hmark
    have hg:g=1:=by
      apply mul_right_cancel (b:=aux z)
      rw [←hmark,one_mul]
    have ho:=affOrbitIdentity A (hId hg) t x h
    rw [hclose] at ho
    have ht:h•t=0:=by
      have hh2:x+h•t=x+0:=by rwa [add_zero,eq_comm]
      exact add_left_cancel hh2
    have ht0:t=0:=by
      funext j
      have hcoord:=congrFun ht j
      change (h:ℤ)*t j=0 at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_left (by exact_mod_cast hh.ne')
    apply hnonzero
    unfold increment
    rw [show affOrbit (signedAxis p e) t x 1=signedAxis p e x+t by rfl,hId hg,ht0]
    simp [affOrbit]
  · have hchain:∀k≤h,color v x=color v (affOrbit A t x k):=by
      intro k
      induction k with
      | zero=>intro _;rfl
      | succ k ih=>
        intro hk
        have hkh:k≤h:=by omega
        have hz:∀j,|(affOrbit A t x k-x) j|≤(h:ℤ)*r:=by
          intro j
          exact (actualOrbitBound p e t x r hstep k j).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hkh) hr)
        have hcol:=hColor (affOrbit A t x k) v hz hvbound hv
        change color v (affOrbit A t x k)=color (A v) (A (affOrbit A t x k)+t) at hcol
        rw [hAv] at hcol
        exact (ih hkh).trans hcol
    have he:x+v=affOrbit A t x h:=by dsimp [v];abel
    exact hProper v x hv hvbound (by rw [he];exact hchain h le_rfl)

end
end XuGap.ActualRepairInstructionOrbit851
#print axioms XuGap.ActualRepairInstructionOrbit851.actualScaledOrbitBound
#print axioms XuGap.ActualRepairInstructionOrbit851.actualNearbyDistinct
