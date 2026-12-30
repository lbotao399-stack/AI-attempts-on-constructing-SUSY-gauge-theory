import OriginalActualNativeFaceSelectorBall851
import Mathlib.Tactic

/-! Original Repair1 nearby-color orbit proof on the actual integer
lift of the four-dimensional lattice. Signed coordinate permutation,
affine orbit drift, invariant displacement, and scaled auxiliary
orbit-sum point. No torus averaging or nonintegral point. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section

def signedAxis (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool):Index→+Index where
  toFun x:=fun j=>if e j then -(x (p j)) else x (p j)
  map_zero':=by funext j;by_cases h:e j <;> simp [h]
  map_add' x y:=by funext j;by_cases h:e j <;> simp [h,add_comm]

theorem signedAxisBound (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(x:Index)(r:ℤ)
    (h:∀j,|x j|≤r):∀j,|signedAxis p e x j|≤r:=by
  intro j
  change |if e j then -(x (p j)) else x (p j)|≤r
  by_cases he:e j <;> simp [he,h]

def affOrbit (A:Index→+Index)(t x:Index):ℕ→Index
 | 0=>x
 | k+1=>A (affOrbit A t x k)+t

def linOrbit (A:Index→+Index)(v:Index):ℕ→Index
 | 0=>v
 | k+1=>A (linOrbit A v k)

def increment (A:Index→+Index)(t x:Index)(k:ℕ):Index:=
  affOrbit A t x (k+1)-affOrbit A t x k

theorem incrementStep (A:Index→+Index)(t x:Index)(k:ℕ):
    increment A t x (k+1)=A (increment A t x k):=by
  unfold increment
  change A (affOrbit A t x (k+1))+t-(A (affOrbit A t x k)+t)=A (affOrbit A t x (k+1)-affOrbit A t x k)
  rw [map_sub]
  abel

theorem incrementLinear (A:Index→+Index)(t x:Index)(k:ℕ):
    increment A t x k=linOrbit A (increment A t x 0) k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [incrementStep,ih,linOrbit]

theorem sumIncrement (A:Index→+Index)(t x:Index)(h:ℕ):
    ∑ j∈Finset.range h,increment A t x j=affOrbit A t x h-x:=by
  induction h with
  | zero=>simp [affOrbit]
  | succ h ih=>rw [Finset.sum_range_succ,ih,increment];abel

theorem actualInvariantDisplacement (A:Index→+Index)(t x:Index)(h:ℕ)
    (hA:linOrbit A (increment A t x 0) h=increment A t x 0):
    A (affOrbit A t x h-x)=affOrbit A t x h-x:=by
  have hi:increment A t x h=increment A t x 0:=(incrementLinear A t x h).trans hA
  rw [←sumIncrement,map_sum]
  simp_rw [←incrementStep]
  have h1: (∑ j∈Finset.range h,increment A t x (j+1))+increment A t x 0=
      (∑ j∈Finset.range h,increment A t x j)+increment A t x h:=by
    rw [←Finset.sum_range_succ,Finset.sum_range_succ']
  rw [hi] at h1
  exact add_right_cancel h1

theorem actualIncrementBound (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(t x:Index)(r:ℤ)
    (h:∀j,|increment (signedAxis p e) t x 0 j|≤r)(k:ℕ):
    ∀j,|increment (signedAxis p e) t x k j|≤r:=by
  induction k with
  | zero=>exact h
  | succ k ih=>rw [incrementStep];exact signedAxisBound p e _ r ih

theorem actualOrbitBound (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(t x:Index)(r:ℤ)
    (h:∀j,|increment (signedAxis p e) t x 0 j|≤r)(k:ℕ)(j:Fin 4):
    |affOrbit (signedAxis p e) t x k j-x j|≤(k:ℤ)*r:=by
  induction k with
  | zero=>simp [affOrbit]
  | succ k ih=>
    have hh:=actualIncrementBound p e t x r h k j
    change |affOrbit (signedAxis p e) t x (k+1) j-affOrbit (signedAxis p e) t x k j|≤r at hh
    calc
      _=|(affOrbit (signedAxis p e) t x (k+1) j-affOrbit (signedAxis p e) t x k j)+
          (affOrbit (signedAxis p e) t x k j-x j)|:=by congr 1;ring
      _≤_:=abs_add_le _ _
      _≤r+(k:ℤ)*r:=add_le_add hh ih
      _=((k+1:ℕ):ℤ)*r:=by push_cast;ring

def scaledOrbitPoint (A:Index→+Index)(t x:Index)(h:ℕ):Index:=
  ∑ j∈Finset.range h,affOrbit A t x j

theorem actualAuxOrbitFixed (A:Index→+Index)(t x:Index)(h:ℕ)
    (hclose:affOrbit A t x h=x):
    A (scaledOrbitPoint A t x h)+h•t=scaledOrbitPoint A t x h:=by
  unfold scaledOrbitPoint
  rw [map_sum]
  have ht:h•t=∑ j∈Finset.range h,t:=by simp
  rw [ht,←Finset.sum_add_distrib]
  have he:(∑ j∈Finset.range h,(A (affOrbit A t x j)+t))=
      ∑ j∈Finset.range h,affOrbit A t x (j+1):=by
    apply Finset.sum_congr rfl;intro j _;rfl
  rw [he]
  have hh:(∑ j∈Finset.range h,affOrbit A t x (j+1))+x=
      (∑ j∈Finset.range h,affOrbit A t x j)+affOrbit A t x h:=by
    rw [←Finset.sum_range_succ,Finset.sum_range_succ']
    simp [affOrbit,add_comm]
  rw [hclose] at hh
  exact add_right_cancel hh

end
end XuGap.ActualRepairInstructionOrbit851
#print axioms XuGap.ActualRepairInstructionOrbit851.signedAxisBound
#print axioms XuGap.ActualRepairInstructionOrbit851.actualInvariantDisplacement
#print axioms XuGap.ActualRepairInstructionOrbit851.actualOrbitBound
#print axioms XuGap.ActualRepairInstructionOrbit851.actualAuxOrbitFixed
