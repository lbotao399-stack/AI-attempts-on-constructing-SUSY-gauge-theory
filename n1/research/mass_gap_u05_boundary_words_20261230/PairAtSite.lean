import BoundaryWords.Chiral

/-! Sum the contact-subtracted bilinear at one site over its twelve spin-colour entries. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped BigOperators
variable {i j : Slot n}
open LatticeDag.Symmetry LatticeGap.Xi
variable {x : Site n} {a : ℝ} {α : Fin 4} {y : Fin 3}

def sitePair (x : Site n) := ∑ α : Fin 4, ∑ y : Fin 3, rawPair (x,α,y)

def bareField (x : Site n) (α : Fin 4) (y : Fin 3) := FreeAlgebra.ι ℂ (x,α,y)

omit [NeZero n] in
theorem charge_site (x : Site n) (α : Fin 4) (y : Fin 3) :
    LatticeGap.row (charge (x,α,y)) = ∑ γ, chargeSpin α γ • bareField x γ y := by
  simp [LatticeGap.row,charge,liftSpin,Fintype.sum_prod_type,ite_smul,bareField,ite_and]

omit [NeZero n] in
theorem site_expr (x : Site n) :
    sitePair x = (∑ y, (bareField x 1 y * bareField x 0 y - bareField x 0 y * bareField x 1 y)) +
      ∑ y, (bareField x 2 y * bareField x 3 y - bareField x 3 y * bareField x 2 y) := by
  unfold sitePair rawPair
  simp only [charge_site,XuGap.ActualMicroscopicRowsU01.chargeSpin_literal,Fin.sum_univ_four]
  simp [bareField,Finset.sum_sub_distrib]
  abel

theorem physical_letter (a : ℝ) (U : Config n) (x : Site n) (α : Fin 4) (y : Fin 3) :
    polyAt a U x (gluino α y) = ((a^(-(3:ℝ)/2):ℝ):ℂ) • bareField x α y := by
  have e : factorAt U x (Letter.gluino [] α,y) = bareField x α y :=
    LatticeDag.Xi.row_one _
  simp only [gluino,polyAt,FreeAlgebra.lift_ι_apply,e]
  simp [Letter.weight]

#print axioms BoundaryWords.sitePair
#print axioms BoundaryWords.bareField
#print axioms BoundaryWords.charge_site
#print axioms BoundaryWords.site_expr
#print axioms BoundaryWords.physical_letter

end BoundaryWords
end
