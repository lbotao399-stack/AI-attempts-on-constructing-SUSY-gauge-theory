import TargetContactJets.Exponential

/-! The conserved exponential has value one on the whole diagonal. Its position derivatives in positive-index slots give exactly the free momenta. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open Step16Joint
variable {n : ℕ}
def together (n : ℕ) (x : Chart 4) : Local n := fun i => x (finProdFinEquiv.symm i).1

def liftIndex (j : Fin (4*n)) : Fin (4*(n+1)) :=
  finProdFinEquiv ((finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2.succ)

def phaseMap (p : Chart (4*n)) : Local n →L[ℝ] ℂ :=
  gradient fun i => Complex.I * (insertOrigin p (finProdFinEquiv.symm i).2
    (finProdFinEquiv.symm i).1:ℂ)

theorem phase_at (p : Chart (4*n)) (x : Local n) :
    phaseMap p x = linearPhase (insertOrigin p) (positionBlock x) := by
  rw [phaseMap,gradient_apply,← Equiv.sum_comp (finProdFinEquiv (m:=4) (n:=n+1)),
    Fintype.sum_prod_type,linearPhase]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply,positionBlock]
  ring

theorem zero_at (p : Chart (4*n)) (x : Chart 4) : phaseMap p (together n x) = 0 := by
  rw [phase_at,linearPhase]
  refine Finset.sum_eq_zero fun μ _ => ?_
  simp only [positionBlock,together,Equiv.symm_apply_apply,← Finset.sum_mul,
    ← Complex.ofReal_sum,conserving p μ,Complex.ofReal_zero,zero_mul]

theorem mode_derivative (p : Chart (4*n)) (j : Fin (4*n)) :
    phaseMap p (unitAxis (liftIndex j)) = Complex.I * p j := by
  rw [phaseMap,gradient_axis,liftIndex,Equiv.symm_apply_apply,insert_succ,
    positionBlock,Prod.mk.eta,Equiv.apply_symm_apply]

theorem at_contact (p : Chart (4*n)) (x : Chart 4) {k : ℕ} (a : Fin k → Fin (4*n)) :
    iteratedFDeriv ℝ k (fun y => Complex.exp (phaseMap p y)) (together n x)
        (fun j => unitAxis (liftIndex (a j))) =
      Complex.I ^ k * productAt p a := by
  rw [exponential,zero_at,Complex.exp_zero,one_mul]
  simp only [mode_derivative,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,productAt]

end
end TargetContactJets

#print axioms TargetContactJets.together
#print axioms TargetContactJets.liftIndex
#print axioms TargetContactJets.phaseMap
#print axioms TargetContactJets.phase_at
#print axioms TargetContactJets.zero_at
#print axioms TargetContactJets.mode_derivative
#print axioms TargetContactJets.at_contact
