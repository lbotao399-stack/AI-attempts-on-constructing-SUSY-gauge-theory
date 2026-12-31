import BoundaryWords.ReferenceExpectation
import BoundaryWords.Orders

/-! The physical normalized reading is additive in one marked test while preserving the positions of all noncommuting factors. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}
variable {M : ℕ → ℝ} {D : Notes tr} {z : Constants}
variable {K : Label → ℕ} {V : Label} {w p q : Word}

def inserted (D : Notes tr) (i N : ℕ) (w : Word) :=
  (w.map (fieldAt D i N)).prod

theorem inserted_good (D : Notes tr) (i N : ℕ) (w : Word) :
    inserted D i N w ∈ Good (tr.size i N) := by
  apply LatticeDag.BoundsSplit.good_list
  intro f h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact field_good _ _ _ _

theorem insert_add (D : Notes tr) (i N : ℕ) (h : Conventions D)
    (V : Label) (φ ψ : Test) :
    fieldAt D i N (V,φ+ψ) = fieldAt D i N (V,φ) + fieldAt D i N (V,ψ) := by
  funext U
  simp only [fieldAt,atMark,Pi.add_apply,smear_add_right,map_add,(h.linear i N V).map_add]
  abel

theorem insert_sub (D : Notes tr) (i N : ℕ) (h : Conventions D)
    (V : Label) (φ ψ : Test) (p q : Word) :
    inserted D i N (p ++ (V,φ-ψ)::q) =
      inserted D i N (p ++ (V,φ)::q) - inserted D i N (p ++ (V,ψ)::q) := by
  have g := insert_add D i N h V (φ-ψ) ψ
  rw [sub_add_cancel] at g
  have e := eq_sub_of_add_eq g.symm
  simp only [inserted,List.map_append,List.prod_append,List.map_cons,List.prod_cons,e,
    sub_mul,mul_sub]

theorem inserted_expect (D : Notes tr) (i N : ℕ) (w : Word) :
    wordO D.R D.z i N w = expect (tr.β i N) 0 (inserted D i N w) :=
  field_word _ _ _ _

theorem reading_sub (h : Conventions D) (i N : ℕ)
    (V : Label) (φ ψ : Test) (p q : Word) :
    wordO D.R D.z i N (p ++ (V,φ-ψ)::q) =
      wordO D.R D.z i N (p ++ (V,φ)::q) - wordO D.R D.z i N (p ++ (V,ψ)::q) := by
  simp only [inserted_expect]
  rw [insert_sub _ _ _ h]
  simpa using LatticeDag.BoundsSplit.expect_sub (tr.β i N) 0
    (inserted_good D i N (p ++ (V,φ)::q)) (inserted_good D i N (p ++ (V,ψ)::q)) 1

#print axioms BoundaryWords.inserted
#print axioms BoundaryWords.inserted_good
#print axioms BoundaryWords.insert_add
#print axioms BoundaryWords.insert_sub
#print axioms BoundaryWords.inserted_expect
#print axioms BoundaryWords.reading_sub

end BoundaryWords
end
