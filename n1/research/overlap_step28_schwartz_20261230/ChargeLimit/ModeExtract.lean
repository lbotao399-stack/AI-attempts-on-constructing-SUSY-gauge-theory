import ChargeLimit.ModeColor
import ChargeLimit.ModeTest

/-! The signed spin and link coefficients read through an actual one-letter test. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

open Cube (proj proj_square proj_slide proj_even)
open Channel (Form gammaForm Covector)

def forceVector (g : Fin 4 → Fin 3 → ℝ) (a : Fin 3) : Covector := fun i => g i a

theorem Anti.spin (h : Anti N z) (F : Adapter.Colors)
    (x : Lattice N) (a : Fin 3) (s b : Fin 4) :
    probe (test z x a b) (Adapter.spin F (Center.operator 1) x s) =
      (gammaForm (color F a) * symbol z) s b := by
  rw [probe_spin,spinRead,Finset.sum_eq_single a]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [h.at_site,if_pos rfl,← mul_assoc,contraction]
  · intro d _ hd
    simp [h.at_site,hd]
  simp

theorem Anti.force (h : Anti N z) (g : Fin 4 → Fin 3 → ℝ)
    (x : Lattice N) (a : Fin 3) (s b : Fin 4) :
    probe (test z x a b) (Adapter.row x s g) = Channel.slash (forceVector g a) s b := by
  rw [probe_gauge,Channel.slash,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [h.normalized,forceVector,ite_and]

def record (z : Phase) (x : Lattice N) (a : Fin 3)
    (r : Fin 4 → Grassmann N) : Spin :=
  Matrix.of fun s b => probe (test z x a b) (r s)

theorem Anti.record_spin (h : Anti N z) (F : Adapter.Colors)
    (x : Lattice N) (a : Fin 3) :
    record z x a (Adapter.spin F (Center.operator 1) x) = gammaForm (color F a) * symbol z := by
  ext s b
  exact h.spin F x a s b

theorem Anti.record_force (h : Anti N z) (g : Fin 4 → Fin 3 → ℝ)
    (x : Lattice N) (a : Fin 3) :
    record z x a (fun s => Adapter.row x s g) = Channel.slash (forceVector g a) := by
  ext s b
  exact h.force g x a s b

end ChargeLimit.Dispersion
