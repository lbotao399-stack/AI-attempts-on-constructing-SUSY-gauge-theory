import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The proof-only two-copy swap of one original independent geometric
reference tag. The actual held hard/fallback tag law is NOT independent.
Keep every other tag fixed, and the actual coordinate weights. -/
namespace XuGap
open scoped BigOperators
noncomputable section
universe u v
variable {n:ℕ} {A:Type u} {R:Type v} [CommRing R]
abbrev OriginalGeomPair944 (n:ℕ) (A:Type u):Type u := (Fin n→A)×(Fin n→A)
def originalGeomSwap944 (v:Fin n) (p:OriginalGeomPair944 n A):OriginalGeomPair944 n A :=
  (fun i=>if i=v then p.2 i else p.1 i,fun i=>if i=v then p.1 i else p.2 i)
def originalGeomSwapEquiv944 (v:Fin n):OriginalGeomPair944 n A ≃ OriginalGeomPair944 n A where
  toFun:=originalGeomSwap944 v
  invFun:=originalGeomSwap944 v
  left_inv p:=by apply Prod.ext <;> funext i <;> by_cases h:i=v <;> simp [originalGeomSwap944,h]
  right_inv p:=by apply Prod.ext <;> funext i <;> by_cases h:i=v <;> simp [originalGeomSwap944,h]
def originalGeomHybrid944 (k:ℕ) (p:OriginalGeomPair944 n A) (i:Fin n):A:=
  if i.val<k then p.2 i else p.1 i

def originalGeomWeight944 (w:Fin n→A→R) (θ:Fin n→A):R := ∏ i,w i (θ i)
def originalGeomPairWeight944 (w:Fin n→A→R) (p:OriginalGeomPair944 n A):R:=
  originalGeomWeight944 w p.1 * originalGeomWeight944 w p.2

omit [CommRing R] in
theorem originalGeomHybridSwapBefore944 (v:Fin n) (p:OriginalGeomPair944 n A):
    originalGeomHybrid944 v.val (originalGeomSwap944 v p)=originalGeomHybrid944 (v.val+1) p:=by
  funext i
  by_cases h:i=v
  · subst i; simp [originalGeomHybrid944,originalGeomSwap944]
  · have hval:i.val≠v.val:=fun e=>h (Fin.ext e)
    have hiff:i.val<v.val+1 ↔ i.val<v.val:=by omega
    simp [originalGeomHybrid944,originalGeomSwap944,h,hiff]
omit [CommRing R] in
theorem originalGeomHybridSwapAfter944 (v:Fin n) (p:OriginalGeomPair944 n A):
    originalGeomHybrid944 (v.val+1) (originalGeomSwap944 v p)=originalGeomHybrid944 v.val p:=by
  funext i
  by_cases h:i=v
  · subst i; simp [originalGeomHybrid944,originalGeomSwap944]
  · have hval:i.val≠v.val:=fun e=>h (Fin.ext e)
    have hiff:i.val<v.val+1 ↔ i.val<v.val:=by omega
    simp [originalGeomHybrid944,originalGeomSwap944,h,hiff]

theorem originalGeomPairWeightSwap944 (w:Fin n→A→R) (v:Fin n) (p:OriginalGeomPair944 n A):
    originalGeomPairWeight944 w (originalGeomSwap944 v p)=originalGeomPairWeight944 w p:=by
  unfold originalGeomPairWeight944 originalGeomWeight944
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h:i=v
  · simp [originalGeomSwap944,h,mul_comm]
  · simp [originalGeomSwap944,h]

#print axioms originalGeomHybridSwapBefore944
#print axioms originalGeomHybridSwapAfter944
#print axioms originalGeomPairWeightSwap944
end
end XuGap
