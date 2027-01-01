import TargetCenteredSusceptibility.Linear

/-! Only the two bilinear columns enter each bosonic row. The coefficients can be singular. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open DoubledMassNativeJets DoubledMassNativePhase DoubledMassNativeReparam
open DoubledMassTarget DoubledMassNativeIntegrability
noncomputable section
open TargetReconstruction
variable {N : ℕ+} {c : SU2 → ℝ}
variable {Z : Matrix Paper.Field Paper.Field ℂ}

def Blocks (Z : Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ l l' : Paper.Field, ¬ (l.fermionic ↔ l'.fermionic) → Z l l' = 0

def site (Z : Matrix Paper.Field Paper.Field ℂ) (u : Bool) (x : Lattice N) : Grassmann N :=
  ∑ v : Bool, Z (.bilinear u) (.bilinear v) • bilinear x v

def column (N : ℕ+) (Z : Matrix Paper.Field Paper.Field ℂ) (u : Bool) :=
  ∑ x : Lattice N, site Z u x

theorem row (h : Blocks Z) (u : Bool) (x : Lattice N) (U : GaugeField (N*2)) :
    (∑ k, Z (.bilinear u) k • latticeField x U k) = site Z u x := by
  classical
  have f (k : Paper.Field) : Z (.bilinear u) k • latticeField x U k =
      (if k = .bilinear true then Z (.bilinear u) (.bilinear true) • bilinear x true else 0) +
      (if k = .bilinear false then Z (.bilinear u) (.bilinear false) • bilinear x false else 0) := by
    cases k with
    | bilinear v => cases v <;> simp <;> rfl
    | strength i j a =>
      have t := h (.bilinear u) (.strength i j a) (by simp [Paper.Field.fermionic])
      simp [t]
  simp_rw [f]
  simp [Finset.sum_add_distrib,site]

theorem column_eq (N : ℕ+) (u : Bool) :
    column N Z u = ∑ v, Z (.bilinear u) (.bilinear v) • full N v := by
  simp only [column,site,full,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem recover (N : ℕ+) (r : Bool → ℂ)
    (hr : ∀ v, ∑ u, r u * Z (.bilinear u) (.bilinear v) = 1) :
    ∑ u, r u • column N Z u = ∑ v, full N v := by
  simp_rw [column_eq,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,hr,one_smul]

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.Blocks
#print axioms TargetCenteredSusceptibility.site
#print axioms TargetCenteredSusceptibility.column
#print axioms TargetCenteredSusceptibility.row
#print axioms TargetCenteredSusceptibility.column_eq
#print axioms TargetCenteredSusceptibility.recover
