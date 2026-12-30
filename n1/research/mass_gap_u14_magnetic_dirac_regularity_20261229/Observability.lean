import Regularity.Price

/-!
# A uniform power law for local mass of every smooth twisted harmonic field
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


variable {a x : Vec} {z C L K ε : ℝ} {N : ℕ} {u : Vec → Fiber}

def coefficient (L : ℝ) (N : ℕ) := ((outerPrice L+2*L^2) * (5^N)^2)⁻¹

theorem coefficient_pos (L : ℝ) (N : ℕ) : 0 < coefficient L N := by
  have b := outerPrice_pos L
  unfold coefficient
  positivity

theorem Estimate.integrated (e : Estimate C L N) (p : 0 < z) (m : z ≤ 1)
    (b : a ∈ box) (t : ε ∈ Set.Icc (-1:ℝ) 1) (h : Test u) (d : harmonic ε u) :
    fullMass u ≤ (outerPrice L + 2*L^2)*(amplitude z N)^2 * localMass a z u := by
  let v := trimmed a h
  let A := (outerPrice L+2*L^2)*(amplitude z N)^2
  have f := force_integrable p a N v
  have g := gain_integrable p a N v
  have i := h.portion_cell.const_mul (outerPrice L)
  have j := (h.portion_disk b m).const_mul A
  have l := h.portion_outer.const_mul (2*L^2)
  have r := integral_mono (i.add f) ((g.add j).add l) (e.pointwise p m b t h d)
  rw [integral_add' i f,integral_add' (g.add j) l,integral_add' g j,
    integral_const_mul,integral_const_mul,integral_const_mul] at r
  have o := mul_le_mul_of_nonneg_left h.outer_mass (show (0:ℝ) ≤ 2*L^2 by positivity)
  have c := scaled_carleman p a N v
  unfold fullMass at o
  unfold fullMass localMass
  dsimp only [A] at r
  unfold outerPrice at r ⊢
  linarith only [r,o,c]

theorem Estimate.observe (e : Estimate C L N) (p : 0 < z) (m : z ≤ 1)
    (b : a ∈ box) (t : ε ∈ Set.Icc (-1:ℝ) 1) (h : Test u) (d : harmonic ε u) :
    coefficient L N * z^(4*N) * fullMass u ≤ localMass a z u := by
  have r := e.integrated p m b t h d
  have k : 0 < outerPrice L + 2*L^2 := by have := outerPrice_pos L; positivity
  rw [coefficient,mul_assoc,inv_mul_le_iff₀ (by positivity)]
  rw [amplitude,div_pow,div_pow,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at r
  rwa [mul_comm (z ^ (4*N)),show z^(4*N) = ((z^2)^N)^2 by
    rw [←pow_mul,←pow_mul];congr 1;ring]

theorem power_law : ∃ α : ℝ, ∃ M : ℕ, 0 < α ∧ 0 < M ∧
    ∀ ε ∈ Set.Icc (-1:ℝ) 1, ∀ u, Test u → harmonic ε u →
    ∀ a ∈ box, ∀ z : ℝ, 0 < z → z ≤ 1 →
      α * z^M * fullMass u ≤ localMass a z u := by
  obtain ⟨C,L,N,e⟩ := parameters_exist
  exact ⟨coefficient L N,4*N,coefficient_pos _ _,Nat.mul_pos (by decide) e.lower,
    fun _ t _ h d _ b _ p m => e.observe p m b t h d⟩

#print axioms XuGap.MagneticGrid.Regularity.coefficient
#print axioms XuGap.MagneticGrid.Regularity.coefficient_pos
#print axioms XuGap.MagneticGrid.Regularity.Estimate.integrated
#print axioms XuGap.MagneticGrid.Regularity.Estimate.observe
#print axioms XuGap.MagneticGrid.Regularity.power_law

end XuGap.MagneticGrid.Regularity
