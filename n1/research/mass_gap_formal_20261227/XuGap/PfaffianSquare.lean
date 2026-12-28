import XuGap.PfaffianUnit
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The Pfaffian square for every finite skew matrix

On a complex affine line through the unit skew form, the polynomial
identity holds near zero by the contracting root. Uniqueness for
analytic functions extends it to the entire line, singular endpoints
included. No invertibility premise is used in the extension.
-/

noncomputable section
open Matrix Set Filter Topology
open scoped Matrix.L2OpNorm
namespace XuGap

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

theorem matrixLine_det {A : ℂ → CBlock I}
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun z => A z i j) univ) :
    AnalyticOnNhd ℂ (fun z => (A z).det) univ := by
  simp only [det_apply']
  exact Finset.analyticOnNhd_sum _ fun σ _ =>
    analyticOnNhd_const.mul (Finset.analyticOnNhd_prod _ fun i _ => ha (σ i) i)

theorem matrixLine_pf {A : ℂ → CBlock (Paired P)}
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun z => A z i j) univ) :
    AnalyticOnNhd ℂ (fun z => orderedPf (A z)) univ := by
  simp only [orderedPf, berezinTop, pairingWord, div_eq_mul_inv]
  refine AnalyticOnNhd.mul ?_ analyticOnNhd_const
  exact Finset.analyticOnNhd_sum _ fun σ _ =>
    analyticOnNhd_const.mul (Finset.analyticOnNhd_prod _ fun p _ => ha (σ (p,0)) (σ (p,1)))

theorem orderedPf_square (A : CBlock (Paired P)) (ha : Aᵀ = -A) :
    orderedPf A ^ 2 = A.det := by
  let B := fun z : ℂ => unitSkew P + z • (A - unitSkew P)
  have hs (z : ℂ) : (B z)ᵀ = -B z := by
    simp only [B, transpose_add, transpose_sub, transpose_smul, unitSkew_transpose, ha]
    module
  have hb (i j : Paired P) : AnalyticOnNhd ℂ (fun z => B z i j) univ := by
    simp only [B, add_apply, smul_apply, smul_eq_mul]
    exact analyticOnNhd_const.add (analyticOnNhd_id.mul analyticOnNhd_const)
  have hc : Continuous B := continuous_const.add (continuous_id.smul continuous_const)
  have hd : Continuous (fun z => ‖-unitSkew P * B z - 1‖) :=
    ((continuous_const.mul hc).sub continuous_const).norm
  have h₀ : ‖-unitSkew P * B 0 - 1‖ < 1 := by
    simp [B, neg_mul, unitSkew_square]
  have ht : (fun z => orderedPf (B z) ^ 2) =ᶠ[𝓝 (0 : ℂ)] (fun z => (B z).det) := by
    filter_upwards [hd.continuousAt.eventually_lt continuousAt_const h₀] with z hz
    exact orderedPf_square_near (B z) (hs z) hz
  have hg : AnalyticOnNhd ℂ (fun z => orderedPf (B z) ^ 2) univ :=
    (matrixLine_pf hb).pow 2
  have h := hg.eq_of_eventuallyEq (matrixLine_det hb) ht
  have h₁ : B 1 = A := by simp [B]
  simpa only [h₁] using congrFun h 1

theorem orderedPf_ne_zero (A : CBlock (Paired P)) (ha : Aᵀ = -A) :
    orderedPf A ≠ 0 ↔ A.det ≠ 0 := by
  rw [← orderedPf_square A ha]
  simp

end XuGap

#print axioms XuGap.matrixLine_det
#print axioms XuGap.matrixLine_pf
#print axioms XuGap.orderedPf_square
#print axioms XuGap.orderedPf_ne_zero
