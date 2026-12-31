import SeaDisk.Sea
import SeaDisk.Imaginary
import BoundaryWords.Fourth
import BoundaryWords.ReferenceDensity

/-! Analytic continuation of the fourth power from the positive physical mass segment, configuration by configuration. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open scoped ComplexOrder
variable {x : ℝ}

def massQuad (x : ℝ) : ℂ[X] := C (x:ℂ) + X^2 * C ((1-x:ℝ):ℂ)

theorem quad_real (x t : ℝ) : (massQuad x).eval (t:ℂ) = (massFactor x t:ℂ) := by
  simp only [massQuad,massFactor,eval_add,eval_C,eval_mul,eval_pow,eval_X,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_pow]

def fourthLine (β : ℝ) (U : Config n) : ℂ[X] :=
  C (gaugeDensity β U:ℂ)^4 * ∏ i, massQuad (eigenSquare U i)

theorem mass_segment_ext {P Q : ℂ[X]}
    (e : ∀ x : ℝ, 0 < x → x ≤ 1 → P.eval (x:ℂ) = Q.eval (x:ℂ)) :
    P = Q := by
  refine eq_of_infinite_eval_eq P Q (Set.Infinite.mono ?_
    ((Set.Ioc_infinite (zero_lt_one : (0:ℝ)<1)).image Complex.ofReal_injective.injOn))
  rintro z ⟨x,h,rfl⟩
  exact e x h.1 h.2

theorem density_fourth (he : Even n) (h : gaugeDensity β U ≠ 0) :
    density β U ^ 4 = fourthLine β U := by
  apply mass_segment_ext
  intro m p b
  rw [eval_pow,density_value,bare_real,← sea_val he p b β U,seaDensity,
    Complex.ofReal_mul,mul_pow,← Complex.ofReal_pow ‖vacuum U m‖,fourth he h p.le b,Complex.ofReal_prod,
    fourthLine,eval_mul,eval_pow,eval_C,eval_prod]
  simp only [quad_real]

#print axioms SeaDisk.massQuad
#print axioms SeaDisk.quad_real
#print axioms SeaDisk.fourthLine
#print axioms SeaDisk.mass_segment_ext
#print axioms SeaDisk.density_fourth

end SeaDisk
end
