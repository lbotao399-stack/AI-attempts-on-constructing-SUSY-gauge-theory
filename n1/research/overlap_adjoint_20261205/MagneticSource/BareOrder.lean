import BareDet

/-!
# Common order with new pairs at the front
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}

def firstTwo (k : ℕ) : Fin 2 ⊕ Fin k ≃ Fin (k+2) where
  toFun
    | .inl i => Fin.cases 0 (fun _ => Fin.succ 0) i
    | .inr i => i.succ.succ
  invFun i := Fin.cases (Sum.inl 0)
      (fun j => Fin.cases (Sum.inl 1) (fun t => Sum.inr t) j) i
  left_inv := by
    rintro (i|i)
    · fin_cases i <;> rfl
    · simp
  right_inv i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases <;> rfl

def adjacent : (m : ℕ) → Lines m ≃ Fin (2*m)
  | 0 => Equiv.equivOfIsEmpty (Lines 0) (Fin 0)
  | m+1 => ((splitLines m).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (adjacent m))).trans (firstTwo _)

structure Bare (n m : ℕ) where
  v : Fin (2*m) → Fields n
  pair : ∀ i, v (adjacent m (i,1)) = gridJ physicalJ (v (adjacent m (i,0)))

def Bare.add (a : Bare n m) (u : Fields n) : Bare n (m+1) where
  v := Fin.cons u (Fin.cons (gridJ physicalJ u) a.v)
  pair := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have e (j : Fin 2) : adjacent (m+1) (i.succ,j) = (adjacent m (i,j)).succ.succ :=
        by rw [adjacent]; rfl
      simp only [e,Fin.cons_succ,a.pair]

def Bare.ket (a : Bare n m) := filled (List.ofFn a.v)

theorem bare_front (a : Bare n m) (u : Fields n) :
    (a.add u).ket = insertField u (insertField (gridJ physicalJ u) a.ket) := by
  change filled (List.ofFn (Fin.cons u (Fin.cons (gridJ physicalJ u) a.v))) = _
  rw [List.ofFn_succ,List.ofFn_succ]
  simp [filled,Bare.ket]

theorem bare_sign (a : Bare n m) (b : Bare n k) (h : Orthonormal ℂ a.v) :
    ⟪a.ket,b.ket⟫_ℂ = (‖⟪a.ket,b.ket⟫_ℂ‖:ℂ) := by
  by_cases e : m=k
  · subst k
    exact signed_cross _ _ h (adjacent m) a.pair b.pair
  have ne : (List.ofFn a.v).length ≠ (List.ofFn b.v).length := by
    simp only [List.length_ofFn]
    omega
  rw [Bare.ket,Bare.ket,degree_zero _ _ ne,norm_zero,Complex.ofReal_zero]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.bare_front
#print axioms XuGap.MagneticGrid.bare_sign
