import SeaDisk.WilsonHops
import TwistedVacuum.Slice

/-! Two opposite hops are distinct, as are all pairs of hops using different axes. The argument includes the seams. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
open TwistedVacuum ThermalWords BoundaryWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {μ ν : Fin 4} {i j : Slot n} {x y : Site n}

theorem moved_axis (hn : EvenBox n) (x : Site n) (μ : Fin 4) :
    coord (advance x μ) μ ≠ coord x μ := by
  intro h
  have e := forward_val x μ
  rw [h] at e
  have := hn.size
  split at e <;> omega

theorem two_hops (hn : EvenBox n) (x : Site n) (μ : Fin 4) :
    advance (advance x μ) μ ≠ x := by
  intro h
  have e := forward_val x μ
  have f := forward_val (advance x μ) μ
  rw [h] at f
  have := hn.size
  split at e <;> split at f <;> omega

theorem apart_spin (hn : EvenBox n) (U : Config n) (μ : Fin 4) :
    Apart (stepSpin U μ) (star (stepSpin U μ)) := by
  intro i j
  by_cases a : stepSpin U μ i j = 0
  · exact Or.inl a
  have t := spin_support a
  right
  rw [Matrix.star_apply,star_eq_zero]
  by_contra g
  have e := spin_support g
  rw [t] at e
  exact two_hops hn _ _ e.symm

theorem adjacent_axis (h : direction U μ i j ≠ 0) :
    j.1 = advance i.1 μ ∨ i.1 = advance j.1 μ := by
  by_cases t : stepSpin U μ i j = 0
  · right
    apply spin_support (U:=U)
    intro e
    apply h
    rw [direction,Matrix.sub_apply,t,Matrix.star_apply,e,star_zero,sub_zero]
  exact Or.inl (spin_support t)

theorem apart_directions (hn : EvenBox n) (U : Config n) (p : μ ≠ ν) :
    Apart (direction U μ) (direction U ν) := by
  intro i j
  by_cases a : direction U μ i j = 0
  · exact Or.inl a
  right
  by_contra g
  have z : coord j.1 μ = coord i.1 μ := by
    rcases adjacent_axis g with h|h
    · rw [h,advance_coord_other _ _ _ p.symm]
    rw [h,advance_coord_other _ _ _ p.symm]
  rcases adjacent_axis a with h|h
  · rw [h] at z
    exact moved_axis hn _ _ z
  rw [h] at z
  exact moved_axis hn _ _ z.symm

#print axioms SeaDisk.moved_axis
#print axioms SeaDisk.two_hops
#print axioms SeaDisk.apart_spin
#print axioms SeaDisk.adjacent_axis
#print axioms SeaDisk.apart_directions

end SeaDisk
end
