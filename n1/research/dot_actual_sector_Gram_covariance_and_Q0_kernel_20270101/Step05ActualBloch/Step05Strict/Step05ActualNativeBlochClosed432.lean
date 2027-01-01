import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The exact lifted Bloch cocycle calculation used to obtain a
uniform-in-coarse-period positive gap. A nontrivial unit-cell
character removes harmonic cochains by a finite geometric
primitive; no finite-N inverse or choice of continuous spectral
vectors is assumed here. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open scoped BigOperators
abbrev RawTopBlochCoord432:=Fin 4→ℤ
abbrev RawTopBlochCochain432:=RawTopBlochCoord432→Fin 4→ℂ

def rawTopBlochShift432(x:RawTopBlochCoord432)(j:Fin 4)(k:ℤ):RawTopBlochCoord432:=
  fun i=>x i+(if i=j then k else 0)

theorem rawTopBlochShiftAdd432(x:RawTopBlochCoord432)(j:Fin 4)(k t:ℤ):
    rawTopBlochShift432 (rawTopBlochShift432 x j k) j t=rawTopBlochShift432 x j (k+t):=by
  funext i
  unfold rawTopBlochShift432
  by_cases h:i=j <;> simp [h] <;> ring

theorem rawTopBlochShiftComm432(x:RawTopBlochCoord432)(i j:Fin 4)(k t:ℤ):
    rawTopBlochShift432 (rawTopBlochShift432 x i k) j t=
      rawTopBlochShift432 (rawTopBlochShift432 x j t) i k:=by
  funext d
  unfold rawTopBlochShift432
  ring

@[simp] theorem rawTopBlochShiftZero432(x:RawTopBlochCoord432)(j:Fin 4):
    rawTopBlochShift432 x j 0=x:=by
  funext d
  simp [rawTopBlochShift432]

def rawTopBlochClosed432(a:RawTopBlochCochain432):Prop:=
  ∀x i j,a x i+a (rawTopBlochShift432 x i 1) j-a (rawTopBlochShift432 x j 1) i-a x j=0

def rawTopBlochCharacter432(L:ℕ)(u:Fin 4→ℂ)(a:RawTopBlochCochain432):Prop:=
  ∀x i j,a (rawTopBlochShift432 x j L) i=u j*a x i

def rawTopBlochPrimitive432(L:ℕ)(u:Fin 4→ℂ)(a:RawTopBlochCochain432)(j:Fin 4)(x:RawTopBlochCoord432):ℂ:=
  (∑k:Fin L,a (rawTopBlochShift432 x j k.val) j)/(1-u j)

theorem rawTopBlochLineStokes432(a:RawTopBlochCochain432)(hc:rawTopBlochClosed432 a)
    (x:RawTopBlochCoord432)(i j:Fin 4)(n:ℕ):
    (∑k∈Finset.range n,(a (rawTopBlochShift432 x j k) j-
      a (rawTopBlochShift432 (rawTopBlochShift432 x i 1) j k) j))=
        a x i-a (rawTopBlochShift432 x j n) i:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,rawTopBlochShiftComm432 x i j 1 n]
    have hh:=hc (rawTopBlochShift432 x j n) i j
    rw [rawTopBlochShiftAdd432] at hh
    push_cast
    linear_combination -hh

theorem rawTopBlochPrimitiveGradient432(L:ℕ)(u:Fin 4→ℂ)(a:RawTopBlochCochain432)
    (hc:rawTopBlochClosed432 a)(hper:rawTopBlochCharacter432 L u a)(j:Fin 4)(hU:u j≠1):
    ∀x i,a x i=rawTopBlochPrimitive432 L u a j x-
      rawTopBlochPrimitive432 L u a j (rawTopBlochShift432 x i 1):=by
  intro x i
  unfold rawTopBlochPrimitive432
  have h:=rawTopBlochLineStokes432 a hc x i j L
  have he (f:ℕ→ℂ):(∑k:Fin L,f k.val)=∑k∈Finset.range L,f k:=by
    classical
    apply Finset.sum_bij (fun k _=>k.val)
    · intro k _
      exact Finset.mem_range.mpr k.isLt
    · intro k _ t _ hkt
      exact Fin.ext hkt
    · intro k hk
      exact ⟨⟨k,Finset.mem_range.mp hk⟩,Finset.mem_univ _,rfl⟩
    · intro k _
      rfl
  rw [←he,Finset.sum_sub_distrib,hper] at h
  rw [←sub_div,h]
  field_simp [sub_ne_zero.mpr (Ne.symm hU)]

theorem rawTopBlochPrimitiveCharacter432(L:ℕ)(u:Fin 4→ℂ)(a:RawTopBlochCochain432)
    (hper:rawTopBlochCharacter432 L u a)(j:Fin 4):
    ∀x i,rawTopBlochPrimitive432 L u a j (rawTopBlochShift432 x i L)=u i*rawTopBlochPrimitive432 L u a j x:=by
  intro x i
  unfold rawTopBlochPrimitive432
  have he (k:Fin L):a (rawTopBlochShift432 (rawTopBlochShift432 x i L) j k.val) j=
      u i*a (rawTopBlochShift432 x j k.val) j:=by
    rw [rawTopBlochShiftComm432 x i j L k.val]
    exact hper _ j i
  simp_rw [he,←Finset.mul_sum]
  ring

theorem rawTopBlochClosedNontrivial432(L:ℕ)(u:Fin 4→ℂ)(a:RawTopBlochCochain432)
    (hc:rawTopBlochClosed432 a)(hper:rawTopBlochCharacter432 L u a)(hne:∃j,u j≠1):
    ∃q:RawTopBlochCoord432→ℂ,
      (∀x i,a x i=q x-q (rawTopBlochShift432 x i 1))∧
      (∀x i,q (rawTopBlochShift432 x i L)=u i*q x):=by
  obtain ⟨j,hj⟩:=hne
  exact ⟨rawTopBlochPrimitive432 L u a j,rawTopBlochPrimitiveGradient432 L u a hc hper j hj,
    rawTopBlochPrimitiveCharacter432 L u a hper j⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochClosedNontrivial432
