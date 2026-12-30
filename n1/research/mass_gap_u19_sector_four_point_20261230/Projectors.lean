import SectorFourth.Alternating
import LatticeDag.TwistedReal

/-! The exact U01 charge projectors give the two dimension-three operators. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix

def chiralForm (p : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  chargeSpin * ((1/2:ℂ) • (if p then 1 + gradingSpin else 1 - gradingSpin))

theorem plus_form : chiralForm true =
    !![0,-1,0,0;1,0,0,0;0,0,0,0;0,0,0,0] :=
  LatticeDag.Xi.plus_matrix

theorem minus_form : chiralForm false =
    !![0,0,0,0;0,0,0,0;0,0,0,1;0,0,-1,0] := by
  have h : chiralForm false = chargeSpin - chiralForm true := by
    have hp : (1 / 2 : ℂ) • (1 - gradingSpin) =
        1 - (1 / 2 : ℂ) • (1 + gradingSpin) := by module
    rw [chiralForm,chiralForm,if_neg Bool.false_ne_true,if_pos rfl,hp,mul_sub,mul_one]
  rw [h,plus_form,XuGap.ActualMicroscopicRowsU01.chargeSpin_literal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def contraction (A : Matrix (Fin 4) (Fin 4) ℂ) : Label :=
  (1/2:ℂ) • ∑ a, ∑ b, A a b • singlet a b

theorem chiral_contraction (p : Bool) : contraction (chiralForm p) = sourceMass p := by
  cases p
  · have h := eq_neg_of_add_eq_zero_left (singlet_alternates 3 2)
    rw [minus_form]
    simp [contraction,sourceMass,Fin.sum_univ_succ,h]
    module
  · have h := eq_neg_of_add_eq_zero_left (singlet_alternates 1 0)
    rw [plus_form]
    simp [contraction,sourceMass,Fin.sum_univ_succ,h]
    module

#print axioms SectorFourth.chiralForm
#print axioms SectorFourth.plus_form
#print axioms SectorFourth.minus_form
#print axioms SectorFourth.contraction
#print axioms SectorFourth.chiral_contraction

end SectorFourth
end
