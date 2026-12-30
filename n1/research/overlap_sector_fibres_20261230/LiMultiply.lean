import CyClaim

/-!
# Multiplication of square-integrable functions by an essentially bounded function
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

def multiply {f : X → ℂ} (h : MemLp f ∞ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL μ ∞ 2 2 (h.toLp f)

theorem multiply_ae {f : X → ℂ} (h : MemLp f ∞ μ) (v : Lp ℂ 2 μ) :
    (multiply h v : X → ℂ) =ᵐ[μ] fun x => f x * v x := by
  let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  have e : (multiply h v : X → ℂ) =ᵐ[μ] fun x => L (h.toLp f x) (v x) :=
    L.coeFn_holder (h.toLp f) v
  filter_upwards [e,h.coeFn_toLp] with x a b
  rw [a,b]
  rfl

#print axioms SectorLInfinity.multiply
#print axioms SectorLInfinity.multiply_ae
end SectorLInfinity
