import NativeFlow.Profile

/-! Use the trajectory spacings at consecutive levels. The derivative length is b squared times the lattice spacing, as in Columns (1). -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {tr : Trajectory} {s t i N r q : ℕ}

structure Width where
  b : ℕ → ℕ
  pos : ∀ s, 0 < b s

def mesh (tr : Trajectory) (s : ℕ) : ℂ := tr.a s

def radius (tr : Trajectory) (w : Width) (s : ℕ) : ℂ :=
  (w.b s : ℂ)^2 * mesh tr s

theorem mesh_ne (tr : Trajectory) (s : ℕ) : mesh tr s ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (tr.a_pos s).ne'

theorem radius_ne (tr : Trajectory) (w : Width) (s : ℕ) : radius tr w s ≠ 0 := by
  have e : (w.b s : ℂ) ≠ 0 := by exact_mod_cast (w.pos s).ne'
  exact mul_ne_zero (pow_ne_zero _ e) (mesh_ne _ _)

theorem factor (tr : Trajectory) (w : Width) (s : ℕ) :
    radius tr w (s+1) / radius tr w s =
      ((w.b (s+1) : ℂ) / w.b s)^2 / (mesh tr s / mesh tr (s+1)) := by
  simp only [radius,div_eq_mul_inv, mul_inv_rev,inv_inv, mul_pow]
  ring

theorem width_norm (tr : Trajectory) (w : Width) (s : ℕ) :
    ‖radius tr w s‖ = (w.b s : ℝ)^2 * tr.a s := by
  rw [radius,mesh,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (tr.a_pos _)]

end NativeFlow

#print axioms NativeFlow.mesh_ne
#print axioms NativeFlow.radius_ne
#print axioms NativeFlow.factor
#print axioms NativeFlow.width_norm
