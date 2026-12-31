import ActualPrePointHeatRowRiesz432

/-! Compact spatial delta has exactly eight primitive sectors
(alpha_i=0 or m); commuting the corresponding finite spatial
derivatives through the actual two-sided heat row gives a finite
sum of bounded left/right spectral factors. No unheated point
row is used. This file pays finite degree and norm bookkeeping. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Complex
open scoped BigOperators
noncomputable section
variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type} [Fintype I]

def actualPrimitiveAlpha (m : ℕ) (b : Fin 3→Bool) (i : Fin 3) : ℕ :=
  if b i then m else 0

theorem actualPrimitiveDegree (m : ℕ) (b : Fin 3→Bool)
    (β : Fin 3→ℕ) (hβ : ∀ i,β i≤actualPrimitiveAlpha m b i) :
    (∑ i,β i)+(∑ i,actualPrimitiveAlpha m b i-β i)≤3*m := by
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ i,actualPrimitiveAlpha m b i := by
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.add_sub_of_le (hβ i)
    _ ≤ ∑ _ : Fin 3,m := Finset.sum_le_sum fun i _=>by
      unfold actualPrimitiveAlpha
      split <;> omega
    _ = _ := by simp

/-- Actual fixed delta primitive sum, preserving order
left heat derivative × physical spatial form × right heat derivative. -/
def actualPrimitiveHeatRows
    (c : I→ℂ) (L R : I→BoundedRow H)
    (B : I→V→ₗ[ℂ] BoundedRow H) : V→ₗ[ℂ] BoundedRow H where
  toFun v := ∑ i,c i • (L i * B i v * R i)
  map_add' v w := by
    simp [map_add,mul_add,add_mul,smul_add,Finset.sum_add_distrib]
  map_smul' z v := by
    simp only [map_smul,mul_smul_comm,smul_mul_assoc,smul_smul,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _=>?_
    rw [mul_comm (c i) z]

/-- On a fixed heat split all derivative orders are paid by their
sum, not separate unbounded spectral factors. Epsilon inverse
powers are literal. The finite index set here is the eight
compact primitive sectors with their multi-index subchoices. -/
theorem actualPrimitiveHeatRowsBound
    (c : I→ℂ) (L R : I→BoundedRow H)
    (B : I→V→ₗ[ℂ] BoundedRow H)
    (a b : I→ℕ) (N M : ℕ)
    (C D E : I→ℝ) (ε : ℝ)
    (he : 0<ε) (he1 : ε≤1) (hC : ∀ i,0≤C i)
    (hD : ∀ i,0≤D i) (hE : ∀ i,0≤E i)
    (hdegree : ∀ i,a i+b i≤M)
    (hL : ∀ i,‖L i‖≤C i*(ε⁻¹)^(a i))
    (hB : ∀ i v,‖B i v‖≤D i*(ε⁻¹)^N*‖v‖)
    (hR : ∀ i,‖R i‖≤E i*(ε⁻¹)^(b i)) :
    ∀ v,‖actualPrimitiveHeatRows c L R B v‖≤
      (∑ i,‖c i‖*C i*D i*E i)*(ε⁻¹)^(N+M)*‖v‖ := by
  intro v
  have hinv : 1≤ε⁻¹ := (one_le_inv₀ he).2 he1
  have hi (i : I) : ‖c i • (L i * B i v * R i)‖ ≤
      (‖c i‖*C i*D i*E i)*(ε⁻¹)^(N+M)*‖v‖ := by
    rw [norm_smul]
    calc
      _ ≤ ‖c i‖*(‖L i‖*‖B i v‖*‖R i‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖c i‖*((C i*(ε⁻¹)^(a i))*(D i*(ε⁻¹)^N*‖v‖)*(E i*(ε⁻¹)^(b i))) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact mul_le_mul (mul_le_mul (hL i) (hB i v) (norm_nonneg _) (by positivity))
          (hR i) (norm_nonneg _) (by positivity)
      _ = (‖c i‖*C i*D i*E i)*(ε⁻¹)^(N+(a i+b i))*‖v‖ := by
        rw [pow_add,pow_add]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hd := hdegree i
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv (by omega)) (by positivity)
  change ‖∑ i,c i • (L i * B i v * R i)‖≤_
  calc
    _ ≤ ∑ i,‖c i • (L i * B i v * R i)‖ := norm_sum_le _ _
    _ ≤ ∑ i,(‖c i‖*C i*D i*E i)*(ε⁻¹)^(N+M)*‖v‖ := Finset.sum_le_sum fun i _=>hi i
    _ = _ := by simp only [Finset.sum_mul]

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPrimitiveDegree
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPrimitiveHeatRowsBound
