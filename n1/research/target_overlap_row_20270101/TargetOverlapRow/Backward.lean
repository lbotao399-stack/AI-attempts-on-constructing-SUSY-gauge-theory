import TargetOverlapRow.Result

/-! The inverse adjoint in the incoming term is evaluated on the same fermion link as its derivative. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix

def previous (x : Paper.Lattice N) (μ : Fin 4) : Paper.Lattice N × Fin 4 :=
  (x - unitStep μ, μ)

def turnColor (x : Paper.Lattice N) (μ : Fin 4) (a b : Fin 3)
    (U : GaugeField (N * 2)) : ℂ :=
  adjoint (fermionLinks U (previous x μ))⁻¹ a b

theorem continuous_color (x : Paper.Lattice N) (μ : Fin 4) (a b : Fin 3) :
    Continuous (turnColor x μ a b) := by
  have p := (continuous_apply (previous x μ)).comp (links_continuous (N := N))
  exact (adjoint_continuous.comp p.inv).matrix_elem a b

theorem colors (x : Paper.Lattice N) (μ : Fin 4) (a : Fin 3) (U : GaugeField (N*2)) :
    (∑ b, ‖turnColor x μ a b U‖) ≤ √3 := by
  let R := adjoint (fermionLinks U (previous x μ))⁻¹
  have h : R * Rᴴ = 1 := (adjoint_unitary _).2
  have s : ∑ b, ‖R a b‖^2 = 1 := by
    apply Complex.ofReal_injective
    have u := congrFun (congrFun h a) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Matrix.one_apply_eq] at u
    simpa only [Complex.ofReal_sum, Complex.sq_norm, Complex.ofReal_one] using u
  have g := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖R a b‖) (fun _ => 1)
  simp only [s, mul_one, one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at g
  exact (Real.le_sqrt (by positivity) (by norm_num)).mpr g

theorem outgoing {x y : Paper.Lattice N} (μ : Fin 4) {m : ℕ}
    (d : 1 + m * 2 < separation y x) : far m y (x, μ) := .inl d

theorem incoming {x y : Paper.Lattice N} (μ : Fin 4) {m : ℕ}
    (d : 1 + m * 2 < separation y x) : far m y (previous x μ) := by
  right
  simpa only [previous, sub_add_cancel] using d

end
end TargetOverlapRow

#print axioms TargetOverlapRow.previous
#print axioms TargetOverlapRow.turnColor
#print axioms TargetOverlapRow.continuous_color
#print axioms TargetOverlapRow.colors
#print axioms TargetOverlapRow.outgoing
#print axioms TargetOverlapRow.incoming
