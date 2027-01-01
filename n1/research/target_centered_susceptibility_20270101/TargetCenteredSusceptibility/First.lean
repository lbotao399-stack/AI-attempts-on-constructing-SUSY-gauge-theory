import TargetCenteredSusceptibility.Flip

/-! Vanishing of the first coefficient for the prescribed index and support. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativePhase
open Paper Matrix Complex Polynomial MeasureTheory
open DoubledMassTarget DoubledMassNativeJets
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators
noncomputable section
variable {N : ℕ+}

theorem flip_coeff (P : ℂ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = P.coeff k * (-1:ℂ)^k := by
  induction P using Polynomial.induction_on' with
  | add A B a b => rw [add_comp,coeff_add,a,b,coeff_add,add_mul]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,neg_pow,
      ← mul_assoc,← map_one (C : ℂ →+* ℂ[X]),← map_neg,← map_pow,← map_mul,
      coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst j; rfl
    · simp

theorem centeredPoint_first_zero (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (k : ℤ) (hidx : latticeIndex cut U=4*k) :
    (centeredPoint cut U).coeff 1=0 := by
  have e := flip_coeff (centeredPoint cut U) 1
  rw [centeredPoint_even cut U h k hidx,pow_one] at e
  linear_combination e/2

/-- Use the index condition only on the support of the Wilson weight. -/
theorem native_center_first_zero (N : ℕ+) (β : ℝ) (c : SU2 → ℝ)
    (hs : ∀ U : GaugeField (N*2), wilsonWeight β c U ≠ 0 →
        Regular (fermionLinks U) ∧ ∃ k : ℤ,
        latticeIndex (fun _ => ((N.val/2:ℕ):ZMod N.val)) (fermionLinks U)=4*k) :
    (nativePoly N β c true).coeff 1=0 := by
  rw [native_coeff N β c true 1 (le_trans (by decide : 1≤2) (component_card_two N))]
  have hzero : (fun U : GaugeField (N*2) => jetDensity β c true 1 U)=0 := by
    funext U
    by_cases hw : wilsonWeight β c U=0
    · simp [jetDensity,hw]
    · obtain ⟨h,k,hidx⟩ := hs U hw
      have e := centeredPoint_first_zero (fun _ => ((N.val/2:ℕ):ZMod N.val)) (fermionLinks U) h k hidx
      rw [centeredPoint,point_coeff _ _ 1 (le_trans (by decide : 1≤2) (component_card_two N))] at e
      unfold jetDensity nativeA nativeB actualD
      simp only [if_true, pow_one,Nat.factorial_one,Nat.cast_one,div_one] at e ⊢
      rw [e,mul_zero]
      rfl
  rw [hzero]
  change (∫ _ : GaugeField (N*2), (0:ℂ) ∂gaugeMeasure (N*2)) / vacuumZ N β c=0
  rw [integral_zero,zero_div]

/-- The fine plaquette condition uses the radius selected for this block size. -/
theorem blocked_center_first_zero :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ (M : ℕ+)
      (β : ℝ) (c : SU2 → ℝ),
      (∀ U : GaugeField (M*2*B*2), wilsonWeight β c U ≠ 0 →
        ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ ε) →
      (nativePoly (M*2*B) β c true).coeff 1=0 := by
  obtain ⟨b,H⟩ := index_multiple
  refine ⟨b,fun B hB => ?_⟩
  obtain ⟨ε,hε,A⟩ := H B hB
  refine ⟨ε,hε,fun M β c guard => ?_⟩
  apply native_center_first_zero
  intro U hw
  exact A M _ U (guard U hw)

end
end DoubledMassNativePhase
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.flip_coeff
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.centeredPoint_first_zero
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.native_center_first_zero
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.blocked_center_first_zero
