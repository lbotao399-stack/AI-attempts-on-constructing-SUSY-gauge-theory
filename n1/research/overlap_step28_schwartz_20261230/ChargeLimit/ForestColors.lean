import ChargeLimit.ForestMinimizer
import ChargeLimit.ForestSU2
import ChargeLimit.TreeMinimum

/-! The three-color Hessian on the entire relative tree slice and its unique minimizer. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

open Whitney (Sites Edges down curl edgeMass energy)
open Tree (kinetic effective block Aligned)
variable {A B : Tree.Links N} {D H : Tree.Links (N*2)}

def Slice (D : Tree.Links (N*2)) := ∀ a, TreeFixed (D a)

def mass (A : Tree.Links N) := ∑ a, edgeMass (A a)

def optimum (N : ℕ+) : Tree.Links N →ₗ[ℝ] Tree.Links (N*2) where
  toFun A := fun a => sectionMap N (A a)
  map_add' A B := by ext a : 1; exact map_add (sectionMap N) _ _
  map_smul' r A := by ext a : 1; exact map_smul (sectionMap N) _ _

theorem optimum_slice (A : Tree.Links N) : Slice (optimum N A) :=
  fun a => opt_fixed (A a)

theorem optimum_project (A : Tree.Links N) : block (optimum N A) = A :=
  funext fun a => opt_down (A a)

theorem optimum_align (A : Tree.Links N) : Aligned (optimum N A) A :=
  fun a => opt_curl (A a)

theorem optimum_energy (A : Tree.Links N) : kinetic (optimum N A) = effective A :=
  (Tree.aligned_iff (optimum_project A)).mp (optimum_align A)

theorem tight (hd : Slice D) (hp : block D = A) (he : kinetic D ≤ effective A) :
    D = optimum N A := by
  have ha := (Tree.aligned_iff hp).mpr (le_antisymm he (Tree.least hp))
  funext a
  exact determine (hd a) (optimum_slice A a)
    ((congrFun hp a).trans (opt_down (A a)).symm)
    ((ha a).trans (opt_curl (A a)).symm)

theorem uniform_gap (hd : Slice D) (hp : block D = 0) : mass D ≤ 32 * kinetic D := by
  rw [mass,kinetic,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => gap (hd a) (congrFun hp a)

theorem estimate (hd : Slice D) (hp : block D = A) :
    mass (D - optimum N A) ≤ 32 * (kinetic D - effective A) := by
  rw [mass,kinetic,effective,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have he := excess (hd a)
  rw [show down (D a) = A a from congrFun hp a] at he
  exact he

end ChargeLimit.Forest
