import LatticeCharacter.Gluino

/-! The odd part of any two-letter word through weight seven has the axial phase given by the two half-turns. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
open LatticeDag LatticeDag.OneMap Recon.Quarter
namespace LatticeCharacter

def defect : Raw →ₗ[ℂ] Raw :=
  (rawQuarter.toLinearMap - Complex.I • inversion.toLinearMap).comp
    (LinearMap.id - par.toLinearMap)

theorem defect_eq (P : Raw) :
    defect P = rawQuarter (P - par P) - Complex.I • inversion (P - par P) := rfl

theorem mixed (u v : Raw) (hu : rawQuarter u = u) (h : inversion u = u)
    (hp : par u = u) (hv : Complex.I • inversion v = rawQuarter v) (hn : par v = -v) :
    defect (u * v) = 0 ∧ defect (v * u) = 0 := by
  constructor <;>
    simp only [defect_eq,map_mul,map_sub,hp,hn,neg_mul,mul_neg,sub_neg_eq_add,map_add,
      hu,h,smul_add]
  · rw [← hv,mul_smul_comm,sub_self]
  · rw [← hv,smul_mul_assoc,sub_self]

theorem defect_pair (p q : Factor) (hw : wordWeight [p,q] ≤ 7) : defect (word [p,q]) = 0 := by
  have cp (a b : Fin 4) (c : Fin 3) :
      rawQuarter (FreeAlgebra.ι ℂ (.curv [] a b,c)) = FreeAlgebra.ι ℂ (.curv [] a b,c) := by
    rw [rawQuarter_gen]; simp [factorPhase,letterPhase]
  have cc (a b : Fin 4) (c : Fin 3) :
      par (FreeAlgebra.ι ℂ (.curv [] a b,c)) = FreeAlgebra.ι ℂ (.curv [] a b,c) := by
    rw [par_ι]; simp [Exchange.isGluino]
  have gl (ds : List (Fin 4)) (i : Fin 4) (c : Fin 3) :
      par (FreeAlgebra.ι ℂ (.gluino ds i,c)) = -FreeAlgebra.ι ℂ (.gluino ds i,c) := by
    rw [par_ι]; simp [Exchange.isGluino]
  obtain ⟨⟨ds,a,b⟩ | ⟨ds,i⟩,c⟩ := p
  all_goals
    obtain ⟨⟨es,d,e⟩ | ⟨es,j⟩,k⟩ := q
    all_goals
      simp only [wordWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Letter.weight] at hw
      simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  · omega
  · obtain rfl : ds = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : es = [] := List.length_eq_zero_iff.mp (by omega)
    exact (mixed _ _ (cp ..) (invert_curv ..) (cc ..) (invert_gluino ..) (gl ..)).1
  · obtain rfl : ds = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : es = [] := List.length_eq_zero_iff.mp (by omega)
    exact (mixed _ _ (cp ..) (invert_curv ..) (cc ..) (invert_gluino ..) (gl ..)).2
  · rw [defect_eq,map_mul,gl,gl,neg_mul_neg,sub_self,map_zero,map_zero,smul_zero,sub_zero]

end LatticeCharacter

#print axioms LatticeCharacter.defect_eq
#print axioms LatticeCharacter.mixed
#print axioms LatticeCharacter.defect_pair
