import WeightTurn.Invert

/-! Two consecutive pairs of the actual antilinear reflections. The spin matrices use the order of the covariant field, including complex conjugation on the inner matrix. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open XuGap.ActualFiniteSU2OverlapU01

def spinEntry (μ ν i j : Fin 4) : ℂ :=
  ∑ k, star ((chargeSpin * gammaSpin μ) i k) * (chargeSpin * gammaSpin ν) k j

def diag01 (i : Fin 4) : ℂ := if i.val % 2 = 0 then Complex.I else -Complex.I
def diag23 (i : Fin 4) : ℂ := if i = 0 ∨ i = 3 then -Complex.I else Complex.I

theorem pair01 (i j : Fin 4) :
    spinEntry 0 1 i j = if i = j then diag01 i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [spinEntry,spin_table,spinTable,GaussianInt.toComplex_def,Fin.sum_univ_four,
      diag01]

theorem pair23 (i j : Fin 4) :
    spinEntry 2 3 i j = if i = j then diag23 i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [spinEntry,spin_table,spinTable,GaussianInt.toComplex_def,Fin.sum_univ_four,
      diag23]

theorem spin_line (i : Fin 4) : Complex.I * (diag01 i * diag23 i) = spinPhase i := by
  fin_cases i <;> simp [diag01,diag23,spinPhase,Complex.I_mul_I]

theorem pair_act (μ ν : Fin 4) (d : Fin 4 → ℂ)
    (h : ∀ i j, spinEntry μ ν i j = if i = j then d i else 0)
    (ds : List (Fin 4)) (i : Fin 4) (a : Fin 3) :
    Symmetry.refl ν (Symmetry.refl μ (FreeAlgebra.ι ℂ (.gluino ds i,a))) =
      (Symmetry.sign μ ds * Symmetry.sign ν ds) •
        d i • FreeAlgebra.ι ℂ (.gluino ds i,a) := by
  rw [refl_ι,refl_gluino]
  change _ • (∑ j, spinEntry μ ν i j • FreeAlgebra.ι ℂ ((.gluino ds j,a) : Factor)) = _
  simp [h,ite_smul]

end WeightTurn

#print axioms WeightTurn.pair01
#print axioms WeightTurn.pair23
#print axioms WeightTurn.spin_line
#print axioms WeightTurn.pair_act
