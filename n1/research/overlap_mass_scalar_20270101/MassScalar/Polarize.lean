import LatticeDag.Split.Charges.Halves

/-! Polarization on the entire label space. Compare LatticeDag.NameList.square_of_half, which instead transports the components of a given vector. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
namespace MassScalar

variable {T : Theory}

theorem polarize (sp : ChargeSpinT T) (z : ∀ V, T.δ 0 (T.δ 0 V) = 0)
    (α β : Fin 2) (V : T.L) : T.δ α (T.δ β V) + T.δ β (T.δ α V) = 0 := by
  -- the square of `x₀ Q₀ + x₁ Q₁` for a row `x` of a matrix of `SL2` with rows `x, y`
  have key (x : Fin 2 → ℂ) (y : Fin 2 → ℂ) (d : x 0 * y 1 - x 1 * y 0 = 1)  :
      ∑ i, ∑ j, (x i * x j) • T.δ i (T.δ j V) = 0 := by
    let M : SL2 := ⟨!![x 0, x 1; y 0, y 1], by rw [Matrix.det_fin_two_of]; exact d⟩
    have m (i) : (M⁻¹⁻¹).1 0 i = x i := by rw [inv_inv]; fin_cases i <;> rfl
    have r (V) : T.rot (M⁻¹, 1) (T.δ 0 V) = ∑ i, x i • T.δ i (T.rot (M⁻¹, 1) V) := by simp only [sp.spin, m]
    have back : T.rot (M⁻¹, 1) (T.rot (M, 1) V) = V := by
      rw [← Module.End.mul_apply, ← map_mul, show ((M⁻¹, 1) : SL2 × SL2) * (M, 1) = 1 from Prod.ext (inv_mul_cancel M) (one_mul 1), map_one]; rfl
    have e : T.δ 0 (T.δ 0 (T.rot (M, 1) V)) = 0 := z _
    have e := congrArg (T.rot (M⁻¹, 1)) e
    rw [r, map_zero] at e
    simp only [r, back, map_sum, map_smul, Finset.smul_sum, smul_smul] at e
    exact e
  have k1 := key ![0, 1] ![-1, 0] (by simp)
  have k2 := key ![1, 1] ![0, 1] (by simp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, zero_mul, mul_one, zero_smul, one_smul, zero_add,
    z] at k1 k2
  rw [k1, add_zero] at k2
  fin_cases α <;> fin_cases β
  · change T.δ 0 (T.δ 0 V) + T.δ 0 (T.δ 0 V) = 0
    rw [z, add_zero]
  · exact k2
  · exact (add_comm _ _).trans k2
  · change T.δ 1 (T.δ 1 V) + T.δ 1 (T.δ 1 V) = 0
    rw [k1, add_zero]

theorem barred (sp : ChargeSpinT T) (sv : ∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V)))
    (ss : ∀ V, T.star (T.star V) = V)
    (anti : ∀ α β V, T.δ α (T.δ β V) + T.δ β (T.δ α V) = 0)
    (α β : Fin 2) (V : T.L) : T.δb α (T.δb β V) + T.δb β (T.δb α V) = 0 := by
  have rule (i j W) : T.star (T.δ i (T.δ j W)) = -T.δb i (T.δb j (T.star W)) := by
    rw [sv, Charges.par_δ sp, map_neg, sv, Xi.par_par, map_neg]
  have k := congrArg T.star (anti α β (T.star V))
  rw [map_add, map_zero, rule, rule, ss, ← neg_add, neg_eq_zero] at k
  exact k

end MassScalar

#print axioms MassScalar.polarize
#print axioms MassScalar.barred
