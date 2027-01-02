import TargetThinPolynomials.Strength

/-! Read the left coefficient of the actual wave matrix. Cancellations inside the row sum take place before the absolute values. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
def rowCost (Z : Matrix Paper.Field Paper.Field ℂ) (u : Paper.Field → ℂ) :=
  ∑ k, ‖∑ l, u l * Z l k‖ * tariff k

theorem basis_expand (u : Paper.Field → ℂ) :
    (∑ l, u l • (Pi.single l 1 : Paper.Field → ℂ)) = u := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem target_identity (X : RawArray p K Z) (u : Paper.Field → ℂ)
    (x : Lattice (K m n)) (U : GaugeField (K m n * 2)) :
    X.Φ m n (X.b u) x U =
      ∑ k, (∑ l, u l * Z m n l k) • latticeField x U k := by
  have h := congrArg (fun v => X.Φ m n (X.b v) x U) (basis_expand u)
  rw [← h]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, X.target,
    Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem target_cost (X : RawArray p K Z) (u : Paper.Field → ℂ)
    (x : Lattice (K m n)) :
    costs 2 (rowCost (Z m n) u) (X.Φ m n (X.b u) x) := by
  let z := fun k => ∑ l, u l * Z m n l k
  let f : Paper.Field → Observable (K m n) := fun k => z k • (fun U => latticeField x U k)
  have h := costs.sum Finset.univ f (fun k => ‖z k‖ * tariff k)
    (fun k _ => (original x k).scale (z k))
  have e : (∑ k, f k) = X.Φ m n (X.b u) x := by
    funext U
    rw [target_identity X u, Finset.sum_apply]
    rfl
  rw [e] at h
  exact h

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.rowCost
#print axioms TargetThinPolynomials.basis_expand
#print axioms TargetThinPolynomials.target_identity
#print axioms TargetThinPolynomials.target_cost
