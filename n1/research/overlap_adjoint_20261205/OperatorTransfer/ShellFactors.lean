import CubicSum

/-!
# A single regular inverse on the punctured normalized shell

The two real longitudinal slots and one complex transverse slot
give a sum of three squares. Only their sum is inverted. Each of
the resulting compact profiles is fixed before taking either limit.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

local notation "LinearChange" => Momentum →ₗ[ℝ] Momentum
local notation "Change" => Momentum ≃L[ℝ] Momentum

open scoped ContDiff ENat

def slot (i : Fin 4) : Momentum →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

def middle : Momentum →L[ℝ] ℂ := slot 1 + Complex.I • slot 2

def offsetSlot (z : Z) (w : Momentum) : Momentum →L[ℝ] ℂ :=
  ((frameMap z w) 1 : ℂ) • slot 1 + ((frameMap z w) 2 : ℂ) • slot 2

def weightedTest (f : CompactTransfer) (A : Momentum →L[ℝ] ℂ) : CompactTransfer where
  f k := f.f k * A k
  smooth := f.smooth.mul A.contDiff
  compact := f.compact.mul_right

def inverseShell : CompactTransfer where
  f k := nullShell.f k * (↑(‖k‖^2) : ℂ)⁻¹
  compact := nullShell.compact.mul_right
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k ∈ tsupport nullShell.f
    · have hs : ContDiff ℝ ∞ (fun x : Momentum => (↑(‖x‖^2) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq ℝ)
      have hn : k ≠ 0 := by intro h; exact nullShell_support (h ▸ hk)
      exact nullShell.smooth.contDiffAt.mul (hs.contDiffAt.inv (by
        change (↑(‖k‖^2) : ℂ) ≠ 0
        exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))))
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hk] with x hx
      rw [show nullShell.f x = 0 from hx,zero_mul]

theorem slot_norm (k : Momentum) :
    slot 0 k * slot 0 k + conj (middle k) * middle k + slot 3 k * slot 3 k =
      (↑(‖k‖^2) : ℂ) := by
  change (k 0:ℂ)*k 0 + conj ((k 1:ℂ) + Complex.I*k 2) * ((k 1:ℂ) + Complex.I*k 2)
    + (k 3:ℂ)*k 3 = _
  rw [four_sq,map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal]
  push_cast
  linear_combination -((k 2:ℂ)^2) * Complex.I_sq

theorem shell_factors (k : Momentum) :
    (weightedTest (weightedTest inverseShell (slot 0)) (slot 0)).f k +
    (weightedTest (weightedTest inverseShell (Complex.conjCLE.toContinuousLinearMap.comp middle)) middle).f k +
    (weightedTest (weightedTest inverseShell (slot 3)) (slot 3)).f k = nullShell.f k := by
  change inverseShell.f k * slot 0 k * slot 0 k + inverseShell.f k * conj (middle k) * middle k +
      inverseShell.f k * slot 3 k * slot 3 k = _
  rw [mul_assoc,mul_assoc (inverseShell.f k) (conj _),← mul_add,
    mul_assoc (inverseShell.f k) (slot 3 k),← mul_add,slot_norm]
  by_cases hk : nullShell.f k = 0
  · simp [inverseShell,hk]
  have h : k ≠ 0 := by
    intro e
    subst k
    exact nullShell_support (subset_closure (s := Function.support _) hk)
  exact inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr h))) _


open Continuum
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {z : Z}

theorem cubic_split {hd : det z (perp z) = 1} {B : ℝ → H →L[ℂ] H}
    (pos : ∀ f, cubicPatch m hd B (weightedTest f (slot 0)))
    (mix : ∀ f, cubicPatch m hd B (weightedTest f middle))
    (neg : ∀ f, cubicPatch m hd B (weightedTest f (slot 3))) :
    cubicPatch m hd B nullShell := by
  let f : Fin 3 → CompactTransfer := ![
    weightedTest (weightedTest inverseShell (slot 0)) (slot 0),
    weightedTest (weightedTest inverseShell (Complex.conjCLE.toContinuousLinearMap.comp middle)) middle,
    weightedTest (weightedTest inverseShell (slot 3)) (slot 3)]
  apply cubic_pieces f
  · intro k
    rw [Fin.sum_univ_three]
    exact shell_factors k
  · intro i
    fin_cases i
    · exact pos _
    · exact mix _
    · exact neg _

#print axioms XuGap.EnergyUnits.slot_norm
#print axioms XuGap.EnergyUnits.shell_factors
#print axioms XuGap.EnergyUnits.cubic_split
end EnergyUnits
end XuGap
