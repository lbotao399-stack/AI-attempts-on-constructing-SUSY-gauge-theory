import CartanTransport
import ChargedIndex
import OddFloor

/-! The single oriented vacuum coefficient on the actual charge line.
Only the final integrated implications require lower and upper multiplicity inputs. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def chargedCount (N : Side) (l : Label) (α : Axis → ℝ) :=
  lineDim (N:=N) (angle l α) (0,0)

def chargedIndex (N : Side) (l : Label) (α : Axis → ℝ) :=
  lineIndex (N:=N) (angle l α) (0,0)

theorem magnetic_count (N : Side) (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val) :
    kernelDim (magnetic N l α) 0 = 2 * chargedCount N l α :=
  charged_double (angle l α) (magnetic_cap N l α hn)

theorem transported_count (N : Side) (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val)
    (z : Signs N) : kernelDim (recentered N l α z) 0 = 2 * chargedCount N l α :=
  (change_kernel _ (magnetic_cap N l α hn) z 0).trans (magnetic_count N l α hn)

theorem magnetic_index (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val) (e : Order N) :
    (gamma e (magnetic N l α) * (1 - dir e (magnetic N l α))).trace =
      ((2 * chargedIndex N l α : ℤ) : ℂ) := by
  have p := magnetic_cap N l α hn
  rw [trace_index e _ p]
  exact congrArg Int.cast (charged_chiral_difference (angle l α) p e)

theorem charge_residue (β : ℝ) (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val)
    (e : Order N) (law : OddTraceLaw β l e) :
    ∃ k : ℤ, chargedIndex N l α = 1 + 2*k := by
  obtain ⟨k,hk⟩ := law _ (magnetic_supported β N l α hn)
  rw [magnetic_index l α hn e] at hk
  have q : 2 * chargedIndex N l α = 2 + 4*k := Int.cast_injective hk
  exact ⟨k,by omega⟩

theorem magnetic_mass_order (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (z : Signs N) :
    (∀ j, j < chargedCount N l α → coeffAt e j (recentered N l α z) = 0) ∧
    0 < (coeffAt e (chargedCount N l α) (recentered N l α z)).re := by
  have cap := magnetic_cap N l α hn
  have h : zeroPairs (magnetic N l α) = chargedCount N l α := by
    rw [zeroPairs,magnetic_count N l α hn]
    omega
  constructor
  · intro j hj
    rw [recentered,change_coefficient]
    exact coeff_below e _ cap n even j (by rw [h]; exact hj)
  rw [recentered,change_coefficient,← h]
  exact coeff_leading e _ cap n even

theorem magnetic_coeff_one (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (z : Signs N) :
    0 < (coeffAt e 1 (recentered N l α z)).re ↔ chargedCount N l α = 1 := by
  obtain ⟨below,lead⟩ := magnetic_mass_order l α hn n even e z
  constructor
  · intro pos
    have le : chargedCount N l α ≤ 1 := by
      by_contra! h
      rw [below 1 h] at pos
      exact lt_irrefl _ pos
    by_contra ne
    have q : zeroPairs (magnetic N l α) = 0 := by
      rw [zeroPairs,magnetic_count N l α hn]
      omega
    rw [recentered,change_coefficient,coeff_parity e _ (magnetic_cap N l α hn)
        n even 1 (by rw [q]; decide)] at pos
    exact lt_irrefl _ pos
  intro eq
  rwa [eq] at lead

#print axioms magnetic_count
#print axioms transported_count
#print axioms magnetic_index
#print axioms charge_residue
#print axioms magnetic_mass_order
#print axioms magnetic_coeff_one
end Actual1655.EvenFlux
