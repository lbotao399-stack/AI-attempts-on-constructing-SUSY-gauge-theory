import ActiveLaw.Completion

/-! The original normalized Gaussian measure has its exact partition factor. Use the whitening map on the same active precision and its real counting determinant. -/
namespace XuGap.ActiveLaw
noncomputable section
open scoped BigOperators

open Matrix MeasureTheory Filter Topology
open WindowLog (Split)
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C : Matrix G G ℝ} {s : Finset G} {g : ℝ} {z : G → ℝ}

theorem whiten_det (c : C.PosDef) {V : Matrix G G ℝ} (e : star V*C⁻¹*V=1) :
    |V.det| = Real.sqrt C.det := by
  have l : star V*(C⁻¹*V)=1 := by rwa [← Matrix.mul_assoc]
  have k : C⁻¹*(V*star V)=1 := by rw [← Matrix.mul_assoc]; exact mul_eq_one_comm.mp l
  have b : V*star V = C := (Matrix.inv_eq_right_inv k).symm.trans
    (Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul C (Matrix.isUnit_iff_isUnit_det C |>.mp c.isUnit)))
  rw [← b,Matrix.det_mul,star_eq_conjTranspose,det_conjTranspose,star_trivial,
    ← sq,Real.sqrt_sq_eq_abs]

theorem standard (Q V : Matrix G G ℝ) (e : star V*Q*V = 1) :
    (∫ z : G → ℝ, Real.exp (-originalRealQuadratic944 Q (V.toLin' z)/2)) =
      (Real.sqrt (2*Real.pi))^Fintype.card G := by
  have a (z : G → ℝ) :
      -originalRealQuadratic944 Q (V.toLin' z)/2 = ∑ i, -(1/2:ℝ)*(z i)^2 := by
    rw [originalRealQuadraticCongr944,e,← diagonal_one,originalRealQuadraticDiagonal944]
    simp only [one_mul]
    rw [← Finset.sum_neg_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [a]
  rw [originalGaussianSeparated944 (fun _ => (1/2:ℝ)),Finset.prod_const,Finset.card_univ]
  rw [show Real.pi/(1/2) = 2*Real.pi by ring]

theorem partition (c : C.PosDef) :
    originalGaussianPartition944 C⁻¹ =
      (Real.sqrt (2*Real.pi))^Fintype.card G * Real.sqrt C.det := by
  obtain ⟨V,u,hv,e,_⟩ := originalWhitenTilt944 C⁻¹ 0 c.inv isHermitian_zero
  have m := originalRealQuadraticMeas944 C⁻¹
  have h := originalCommonGaussianChange944 V hv
    (fun z => Real.exp (-originalRealQuadratic944 C⁻¹ z/2)) (by fun_prop)
  rw [standard _ _ e,abs_inv] at h
  rw [← whiten_det c e,h,mul_comm,mul_inv_cancel_left₀ (abs_ne_zero.mpr hv)]
  rfl

theorem prefactor (c : C.PosDef) (hg : 0 < g) :
    g^Fintype.card G * originalGaussianPartition944 C⁻¹ =
      Real.sqrt (2*Real.pi*g^2)^Fintype.card G * Real.sqrt C.det := by
  rw [partition c,Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq hg.le,
    ← mul_assoc,← mul_pow,mul_comm g]

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.whiten_det
#print axioms XuGap.ActiveLaw.standard
#print axioms XuGap.ActiveLaw.partition
#print axioms XuGap.ActiveLaw.prefactor
