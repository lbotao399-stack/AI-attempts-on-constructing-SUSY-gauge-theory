import RootSite

/-!
# Existence and uniqueness of the centered scalar potential on the literal four-torus
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}
def rootMean (f : Site n → ℝ) := ((n:ℝ)^4)⁻¹ * ∑ z, f z

def rootGreen (x : Site n) (f : Site n → ℝ) : Prop :=
  (∑ z, f z) = 0 ∧ ∀ g, rootEnergy f g = g x - rootMean g

omit [NeZero n] in
theorem rootPoint.pair (x : Site n) (g : Site n → ℝ) :
    ∑ z, g z * rootPoint x z = g x - rootMean g := by
  simp [rootPoint,rootMean,mul_sub,Finset.sum_sub_distrib,mul_ite,← Finset.sum_mul,mul_comm]

theorem rootGreen.of_lap (e : rootLap n f = rootPoint x) : rootGreen x f := by
  have w := rootLap.read f (fun _ => 1)
  have h : (∑ z, f z) = 0 := by
    rw [e] at w
    simp only [one_mul,rootPoint.centered] at w
    have z : rootEnergy (fun _ => 1) f = 0 := by simp [rootEnergy,rootEdge]
    rw [z,zero_add,sum_const,card_univ,nsmul_eq_mul,mul_one] at w
    exact (mul_eq_zero.mp w.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine ⟨h,fun g => ?_⟩
  have t := rootLap.read f g
  rw [e,h,mul_zero,add_zero,rootPoint.pair,rootEnergy.comm] at t
  exact t.symm

theorem rootGreen.lap (h : rootGreen x f) : rootLap n f = rootPoint x := by
  funext z
  change rootEnergy (rootPoint z) f + ∑ y, f y = _
  rw [h.1,add_zero,rootEnergy.comm,h.2,rootMean,rootPoint.centered,mul_zero,sub_zero]
  simp [rootPoint,eq_comm]

theorem rootGreen.unique (x : Site n) : ∃! f, rootGreen x f := by
  obtain ⟨f,u⟩ := LinearMap.surjective_of_injective (rootLap.injective n) (rootPoint x)
  exact ⟨f,rootGreen.of_lap u,fun _ h => rootLap.injective n (h.lap.trans u.symm)⟩

theorem rootGreen.energy (h : rootGreen x f) : rootEnergy f f = f x := by
  rw [h.2,rootMean,h.1,mul_zero,sub_zero]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootPoint.pair
#print axioms XuGap.MagneticGrid.Centered.rootGreen.of_lap
#print axioms XuGap.MagneticGrid.Centered.rootGreen.lap
#print axioms XuGap.MagneticGrid.Centered.rootGreen.unique
#print axioms XuGap.MagneticGrid.Centered.rootGreen.energy

/-!
# A pointwise variance lower bound from the eight incident directed bonds
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}

theorem rootEnergy.expand (f g : Site n → ℝ) :
    rootEnergy (f-g) (f-g) = rootEnergy f f - 2*rootEnergy f g + rootEnergy g g := by
  simp only [rootEnergy,rootEdge,Pi.sub_apply,←Finset.sum_add_distrib,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem rootGreen.gain (h : rootGreen x f) (g : Site n → ℝ) :
    2 * (g x - rootMean g) - rootEnergy g g = f x - rootEnergy (f-g) (f-g) := by
  rw [rootEnergy.expand,h.energy,h.2 g]
  ring

theorem rootGreen.lower (h : rootGreen x f) (hn : 1 < n) :
    (1 - ((n:ℝ)^4)⁻¹)^2 ≤ 8*f x := by
  let d := rootPoint x x / 8
  let g := fun z => d*rootPoint x z
  have w : rootMean g = 0 := by
    simp only [g,rootMean,←Finset.mul_sum,rootPoint.centered,mul_zero]
  have a : rootEnergy g g = d^2 * 8 := by
    rw [← rootPoint.energy hn x,Finset.mul_sum]
    exact sum_congr rfl fun p _ => by simp only [rootEdge,g]; ring
  have z := h.gain g
  rw [a,w,sub_zero] at z
  have v := rootEnergy.nonneg (f-g)
  dsimp only [g,d] at z v
  rw [← rootPoint.value x]
  linarith only [z,v]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootEnergy.expand
#print axioms XuGap.MagneticGrid.Centered.rootGreen.gain
#print axioms XuGap.MagneticGrid.Centered.rootGreen.lower
