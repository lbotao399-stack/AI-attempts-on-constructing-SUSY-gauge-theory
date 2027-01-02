import OrderVariation
import SignedVariation
import SignedSymmetry

/-! # Removing the permutation factor for strictly time ordered positions -/
namespace Paper.Occupied
open MeasureTheory
noncomputable section
variable {N : ℕ+} {j : ℕ} (cut : Lattice N) (μ : Measure (GaugeField (N*2)))

theorem sigmaSiteMoment_perm (v : Fin j → Lattice N × Bool) (e : Equiv.Perm (Fin j)) :
    sigmaSiteMoment cut μ (v ∘ e) = sigmaSiteMoment cut μ v := by
  simp only [sigmaSiteMoment,signedPair_product_perm]

theorem sigma_ordered [IsFiniteMeasure μ] (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    (hj : j ≤ 6*N.val^4) (t : Lattice N → ℝ)
    (S : Finset (Fin j → Lattice N)) (ho : ∀ x ∈ S, StrictAnti (t ∘ x)) :
    (∑ x ∈ S, ∑ b : Fin j → Bool, ‖sigmaSiteMoment cut μ (fun i => (x i,b i))‖) ≤
      massCoeff cut μ j / massPartition cut μ 0 := by
  let g := fun p : (Fin j → Lattice N) × (Fin j → Bool) => fun i => (p.1 i,p.2 i)
  have hg : Function.Injective g := by
    intro p q he
    exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun he i))
      (funext fun i => congrArg Prod.snd (congrFun he i))
  have he := order_variation (fun p : Lattice N × Bool => t p.1)
    (fun v => ‖sigmaSiteMoment cut μ v‖) (fun _ => norm_nonneg _)
    (fun v e => congrArg norm (sigmaSiteMoment_perm cut μ v e))
    ((S ×ˢ Finset.univ).image g) (by
      intro v hv
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
      exact ho p.1 (Finset.mem_product.mp hp).1)
  rw [Finset.sum_image hg.injOn,Finset.sum_product,sigmaSiteMoment_variation cut h j hj,
    mul_div_assoc] at he
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast Nat.factorial_pos j :
    (0:ℝ) < j.factorial)).mp he

end
end Paper.Occupied
