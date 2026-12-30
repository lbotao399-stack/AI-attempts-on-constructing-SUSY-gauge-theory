import SectorRunning.Raw
import SectorRunning.Profiles

/-! Polarize actual labels before taking the two-point function. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth

variable {X : Type} [AddCommGroup X] [Module ℂ X]

def mix (V : Six → X) (d : ℝ) (p q : Six) (z : ℂ) : X :=
  factor d p • V p + (z * factor d q) • V q

theorem map_mix {Y : Type} [AddCommGroup Y] [Module ℂ Y] (R : X →ₗ[ℂ] Y)
    (V : Six → X) (d : ℝ) (p q : Six) (z : ℂ) :
    R (mix V d p q z) = mix (fun k => R (V k)) d p q z := by
  simp [mix]

theorem adjoint_mix {V : Six → T.L} (hv : ∀ k, T.star (V k) = V k)
    (d : ℝ) (p q : Six) (z : ℂ) :
    T.star (mix V d p q z) = mix V d p q (conj z) := by
  simp only [mix,map_add,map_smulₛₗ,hv,map_mul,factor_real]

theorem unit_phase (i : Fin 4) : conj (phase i) * phase i = 1 := by
  fin_cases i <;> simp [phase,Complex.I_mul_I]

theorem expand_mix (G : X →ₗ[ℂ] X →ₗ[ℂ] AnalyticPair)
    (V : Six → X) (d x y : ℝ) (p q : Six) (i : Fin 4) :
    G (mix V d p q (conj (phase i))) (mix V d p q (phase i))
        (euclid ![timePoint x,timePoint y]) =
      quad (normalize d (pairAt (fun j k => G (V j) (V k)) x y)) p q i := by
  simp only [mix,quad, normalize_apply, pairAt, Matrix.of_apply,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination factor d q ^ 2 *
    G (V q) (V q) (euclid ![timePoint x,timePoint y]) * unit_phase i

#print axioms SectorRunning.mix
#print axioms SectorRunning.map_mix
#print axioms SectorRunning.adjoint_mix
#print axioms SectorRunning.unit_phase
#print axioms SectorRunning.expand_mix

end SectorRunning
end
