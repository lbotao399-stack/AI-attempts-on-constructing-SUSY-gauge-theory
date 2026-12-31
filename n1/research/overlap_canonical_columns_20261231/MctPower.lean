import MctClaim
import MlyEnd

/-!
# Reciprocal exponents detect all strictly positive exponents
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace MeanScaling

open LevelReadings
open SectorMoments (Width labels)
variable {n m k j : ℕ} {r : ℕ → ℝ} {f g : ℕ → ℂ} {δ : ℝ}
variable {γ : LevelReadings.Index} {T : ℕ → Components n}
variable {F : Retractions}

theorem check_powers (p : ∀ q, 0 < r q) (h : Tendsto r atTop (𝓝 0)) (b : ℝ) (f : ℕ → ℂ) :
    Slow r (fun q => power (r q) (-b) * f q) ↔
      ∀ t : ℕ, Tendsto (fun q => power (r q) (1 / ((t:ℝ)+1) - b) * f q) atTop (𝓝 0) := by
  constructor
  · intro l t
    exact (l (1 / ((t:ℝ)+1)) (by positivity)).congr fun q => by
      rw [sub_eq_add_neg,power_add (p q),mul_assoc]
  intro l ε he
  obtain ⟨t,ht⟩ := exists_nat_one_div_lt he
  have a : Tendsto (fun q => power (r q) (ε - 1 / ((t:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [power,Complex.ofReal_zero] using
      ((tend_power h (sub_pos.mpr ht)).ofReal)
  have z := a.mul (l t)
  rw [mul_zero] at z
  refine z.congr fun q => ?_
  rw [← mul_assoc,← power_add (p q),show ε - 1 / ((t:ℝ)+1) +
    (1 / ((t:ℝ)+1) - b) = ε + -b by ring,power_add (p q),mul_assoc]

theorem letter (D : Table n) (a : γ ∈ multi n) (i : Width n) :
    maps D γ (labels n i) = D ⟨γ,a⟩ i := by
  rw [maps,Basis.constr_basis,atIndex,dif_pos a]

#print axioms MeanScaling.check_powers
#print axioms MeanScaling.letter
end MeanScaling
