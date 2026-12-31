import SectorGap.SingletMix
import LatticeDag.Symmetry

/-!
# A witness against a scalar subtraction

At a single site take the antisymmetric difference of the coefficients
of the two ordered pairs in color 0. It kills the scalar and the symmetric
part of the bilinear. No expectation estimate is inferred.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Symmetry LatticeDag.Ordered
namespace SectorGap.LocalOrder.Square

variable {n : ℕ}

def slots (n : ℕ) : Obs n →ₐ[ℂ] Raw :=
  FreeAlgebra.lift ℂ fun i => FreeAlgebra.ι ℂ (.gluino [] i.2.1, i.2.2)

def pick (s t : Fin 4) :=
  coeffL [(.gluino [] s,0),(.gluino [] t,0)]

theorem pick_word (s t : Fin 4) (l : List Factor) :
    pick s t (LatticeGap.word l) =
      if l = [(.gluino [] s,0),(.gluino [] t,0)] then 1 else 0 :=
  coeff_word _ _

theorem pick_pair (s t i j : Fin 4) :
    pick s t (singletRaw i j) = if i = s ∧ j = t then 1 else 0 := by
  simp [singletRaw,Fin.sum_univ_three,pick_word]

def read (n : ℕ) := (pick 0 1 - pick 1 0).comp (slots n).toLinearMap

variable (x : Site n)

theorem read_one : read n (1 : Obs n) = 0 := by
  have h : (1 : Raw) = LatticeGap.word [] := rfl
  simp only [read,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_one,h,
    LinearMap.sub_apply,pick_word]
  simp

theorem slots_first : slots n (S x) = singletRaw 0 1 := by
  simp [S,J,A,B,slots,up,dn,singletRaw,LatticeGap.word]

theorem slots_second : slots n (T x) = singletRaw 1 0 := by
  simp [T,K,A,B,slots,up,dn,singletRaw,LatticeGap.word]

theorem read_lower : read n (lower x) = 4 := by
  simp only [read,LinearMap.comp_apply,AlgHom.toLinearMap_apply,lower,map_add,map_smul,
    slots_first,slots_second,LinearMap.sub_apply,pick_pair,smul_eq_mul]
  norm_num

variable [NeZero n]

theorem detects : read n (order (S x * S x) - S x * S x) = 4 := by
  rw [square,map_sub,map_add,map_add,map_smul,read_one,read_lower]
  simp

theorem not_scalar (c : ℂ) :
    order (S x * S x) ≠ S x * S x - c • (1 : Obs n) := by
  intro e
  have h := detects x
  rw [e,map_sub,map_sub,map_smul,read_one] at h
  norm_num at h

end SectorGap.LocalOrder.Square

#print axioms SectorGap.LocalOrder.Square.pick_word
#print axioms SectorGap.LocalOrder.Square.pick_pair
#print axioms SectorGap.LocalOrder.Square.read_one
#print axioms SectorGap.LocalOrder.Square.slots_first
#print axioms SectorGap.LocalOrder.Square.slots_second
#print axioms SectorGap.LocalOrder.Square.read_lower
#print axioms SectorGap.LocalOrder.Square.detects
#print axioms SectorGap.LocalOrder.Square.not_scalar
