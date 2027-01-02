import MassSlope
import Paper.Slope

/-! # The two subtracted chiral insertions and the actual mass tangent -/
namespace Paper.Occupied
open Matrix Polynomial
noncomputable section
variable {N : ℕ+}

theorem chargeForm_smul {n : Type*} [Fintype n] [DecidableEq n]
    (a : ℂ) (M : Matrix n n ℂ) : form (a • M) = a • form M := by
  simp only [form,Matrix.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum]
  exact smul_comm _ _ _

theorem chargeForm_sum :
    form (onSpin (N:=N) chargeConj) =
       (1/2:ℂ) • ∑ x : Lattice N, ∑ α, ∑ β, ∑ a : Fin 3,
         chargeConj α β • (gluino (x,α,a) * gluino (x,β,a)) := by
  unfold form
  congr 1
  simp only [Component,Fintype.sum_prod_type,onSpin,of_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_smul,zero_smul,← Finset.ite_sum_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_comm

theorem bilinear_charge_sum (U : GaugeField (N*2)) :
    (1/2:ℂ) • (∑ x : Lattice N, (latticeField x U (.bilinear true) +
        latticeField x U (.bilinear false))) =
      form (onSpin chargeConj) - ((6*N.val^4:ℕ):ℂ) • (1:Grassmann N) := by
  have he : chargeConj * ((1/2:ℂ) • (1 + (1:ℂ) • gammaFive)) +
       chargeConj * ((1/2:ℂ) • (1 + (-1:ℂ) • gammaFive)) = chargeConj := by
    rw [← mul_add]
    have h : (1/2:ℂ) • (1 + (1:ℂ) • gammaFive) +
        (1/2:ℂ) • (1 + (-1:ℂ) • gammaFive) = 1 := by module
    rw [h,mul_one]
  have hs (x : Lattice N) :
      latticeField x U (.bilinear true) + latticeField x U (.bilinear false) =
      (∑ α, ∑ β, ∑ a : Fin 3, chargeConj α β •
        (gluino (x,α,a) * gluino (x,β,a))) - (12:ℂ) • (1:Grassmann N) := by
    simp only [latticeField,ite_true,Bool.false_eq_true,ite_false]
    rw [sub_add_sub_comm]
    congr 1
    · simp only [← Finset.sum_add_distrib,← add_smul,← Matrix.add_apply,he]
    · norm_num [← Nat.cast_smul_eq_nsmul ℂ,← add_smul]
  simp_rw [hs]
  rw [Finset.sum_sub_distrib,smul_sub,chargeForm_sum,Finset.sum_const,
    Finset.card_univ,show Fintype.card (Lattice N) = N.val^4 from YM.Lattice.site_card N,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,smul_smul]
  push_cast
  congr 2
  ring

theorem gaussian_degree (M : FieldOp N) :
    berezinOn (gaussianOn M * form M) =
        ((6*N.val^4:ℕ):ℂ) * berezinOn (gaussianOn M) := by
  let c := fun t : ℝ => 1 + (t:ℂ)
  have hc : HasDerivAt c 1 0 := by
    simpa [c] using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_add (1:ℂ))
  have hz : c 0 = 1 := by simp [c]
  have hg : Slope (fun t => gaussianOn (c t ^ 2 • M))
      (gaussianOn (c 0 ^ 2 • M) * form ((2:ℂ) • M)) := by
    apply slope_gaussian
    intro p q
    simp only [Matrix.smul_apply,smul_eq_mul]
    simpa [hz] using ((hc.pow 2).mul_const (M p q))
  have he (t : ℝ) : berezinOn (gaussianOn (c t ^ 2 • M)) =
      c t ^ Fintype.card (Component N) * berezinOn (gaussianOn M) := by
    have a : (c t • (1:FieldOp N))ᵀ * M * (c t • 1) = c t ^ 2 • M := by
      rw [transpose_smul,transpose_one,smul_mul_assoc,one_mul,mul_smul_comm,
        mul_one,smul_smul,sq]
    rw [← a,← gaussian_subst,berezin_subst,det_smul,det_one,mul_one]
  have hy := hg berezinOn
  simp_rw [he] at hy
  have hp := hy.unique ((hc.pow _).mul_const (berezinOn (gaussianOn M)))
  have hn : Fintype.card (Component N) = 6*N.val^4*2 := by
    simp only [Component,Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    ring
  rw [hz,one_pow,one_smul,chargeForm_smul,mul_smul_comm,map_smul,
    smul_eq_mul,hn,one_pow,mul_one,mul_one] at hp
  push_cast at hp ⊢
  linear_combination (1/2:ℂ) * hp

end
end Paper.Occupied
