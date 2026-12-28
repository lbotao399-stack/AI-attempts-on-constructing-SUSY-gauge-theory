import LocalBounds.AdjointDescent
import LocalBounds.StressTrace
/-! The Pauli conversion carries exchange of spinor indices into
ordinary common-domain reality, component by component. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

variable {H V τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} [AddCommGroup V] [Module ℂ V]
    (M : PointMultiplet S V τ)


theorem Compose.pair_cart {X Y : D1.Vec → Module.End ℂ D}
    (p : ∀ u, CoreAdjoint (X u) (Y (swapPair u))) (i : Fin 4) :
    CoreAdjoint (D1.cart X i) (D1.cart Y i) := by
  have p₀ := p (0,0)
  have p₁ := p (0,1)
  have p₂ := p (1,0)
  have p₃ := p (1,1)
  simp only [swapPair] at p₀ p₁ p₂ p₃
  unfold D1.cart
  split_ifs
  · simpa only [map_div₀,map_one,map_ofNat] using pair_scale (pair_sum p₀ p₃) (1/2)
  · simpa only [map_div₀,map_one,map_ofNat,add_comm (Y (1,0))] using
      pair_scale (pair_sum p₁ p₂) (1/2)
  · simpa only [map_div₀,Complex.conj_I,map_ofNat,neg_div,neg_smul,smul_sub,neg_sub,neg_sub_neg] using
      pair_scale (p₁.sub p₂) (Complex.I/2)
  · simpa only [map_div₀,map_one,map_ofNat] using pair_scale (p₀.sub p₃) (1/2)

theorem Compose.pair_fz (κ : ℝ) (f : τ) (u v : D1.Vec) :
    CoreAdjoint (M.smear f false (D1.fzTensor M κ 0 u v))
      (M.smear f false (D1.fzTensor M κ 0 (swapPair u) (swapPair v))) := by
  have k := pair_scale (pair_sum (pair_mixed M f u v) (pair_mixed M f v u))
    (2 * Complex.I * (κ:ℂ))⁻¹
  simp only [D1.fzTensor,smul_zero,add_zero,map_smul,map_add]
  simpa only [map_inv₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,mul_neg,
    neg_mul,inv_neg,neg_smul,neg_add,neg_neg,smul_add,smul_neg] using k

theorem Compose.axial_cart_real (f : τ) (i : Fin 4) :
    CoreAdjoint (M.smear f false (D1.cart (D1.J M) i))
      (M.smear f false (D1.cart (D1.J M) i)) := by
  rw [Cartesian.map_cart]
  apply pair_cart
  intro u
  simp only [D1.J,M.hJ,Bool.false_eq_true,if_false,swapPair]
  exact (M.fz f).reality u.1 u.2

theorem Compose.stress_cart_real (κ : ℝ) (f : τ) (i j : Fin 4) :
    CoreAdjoint (M.smear f false (D1.cart2 (D1.fzTensor M κ 0) i j))
      (M.smear f false (D1.cart2 (D1.fzTensor M κ 0) i j)) := by
  simp only [D1.cart2,Cartesian.map_cart]
  exact pair_cart (fun u => pair_cart (pair_fz M κ f u) j) i

#print axioms XuGap.Compose.pair_cart
#print axioms XuGap.Compose.pair_fz
#print axioms XuGap.Compose.axial_cart_real
#print axioms XuGap.Compose.stress_cart_real
end XuGap
