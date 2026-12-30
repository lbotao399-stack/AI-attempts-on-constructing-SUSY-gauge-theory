import LossColumn

/-!
# Exact factorization of the defect of a localized contraction
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
variable {A : Matrix (Slot m) (Slot n) ℂ} {r d : ℝ}
open scoped ComplexOrder

theorem rowEstimate.dual (a : rowEstimate A d r) (x : Fields n) :
    ‖actColumn A x‖^2 ≤ r * ‖x‖^2 := by
  let y := actColumn A x
  have j := norm_inner_le_norm (𝕜:=ℂ) x (actColumn Aᴴ y)
  rw [←column_inner,show actColumn A x = y from rfl,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at j
  by_cases h : ‖y‖ = 0
  · change ‖y‖^2 ≤ _
    rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg a.pos (sq_nonneg _)
  have k := pow_le_pow_left₀ (sq_nonneg _) j 2
  rw [mul_pow] at k
  have w := k.trans (mul_le_mul_of_nonneg_left (a.bound y) (sq_nonneg _))
  rw [sq (‖y‖^2),←mul_assoc,mul_comm (‖x‖^2)] at w
  exact le_of_mul_le_mul_right w (sq_pos_of_ne_zero h)

theorem rowEstimate.gram (a : rowEstimate A d r) :
    ((r:ℂ) • (1 : Op n) - Aᴴ*A).PosSemidef := by
  refine ⟨?_,?_⟩
  · unfold IsHermitian
    simp
  intro x
  rw [sub_mulVec,smul_mulVec_assoc,one_mulVec,←mulVec_mulVec,dotProduct_sub,dotProduct_smul]
  let v := (flatten n).symm x
  have t : star x ⬝ᵥ x = (↑(‖v‖^2):ℂ) := by
    rw [Complex.ofReal_pow,←show ⟪v,v⟫_ℂ = (‖v‖:ℂ)^2 from inner_self_eq_norm_sq_to_K v,flatten_inner]
    simp [v]
  have u : star x ⬝ᵥ (Aᴴ *ᵥ A *ᵥ x) = (↑(‖actColumn A v‖^2):ℂ) := by
    rw [Complex.ofReal_pow,←show ⟪actColumn A v,actColumn A v⟫_ℂ = (‖actColumn A v‖:ℂ)^2 from
      inner_self_eq_norm_sq_to_K _,column_inner,flatten_inner]
    simp only [actColumn,LinearEquiv.apply_symm_apply,v]
  rw [t,u,smul_eq_mul,sub_nonneg,←Complex.ofReal_mul]
  exact Complex.real_le_real.mpr (a.dual v)

theorem rowEstimate.complete (a : rowEstimate A d r) :
    ∃ B : Op n, (r:ℂ) • (1 : Op n) = Aᴴ*A+Bᴴ*B := by
  obtain ⟨B,h⟩ := posSemidef_iff_eq_transpose_mul_self.mp a.gram
  exact ⟨B,by rw [←h,add_sub_cancel]⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rowEstimate.dual
#print axioms XuGap.MagneticGrid.Centered.rowEstimate.gram
#print axioms XuGap.MagneticGrid.Centered.rowEstimate.complete

/-!
# The sum of paired responses depends linearly on the matrix of scalar products
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable {a : State n} {f : ι → Fields n} {g : κ → Fields n}
def mixColumns (M : Matrix κ ι ℂ) (f : ι → Fields n) (i : κ) :=
  ∑ j, conj (M i j) • f j

def plusFamily (f : ι → Fields n) := ∀ i, f i ∈ physicalPlus n

omit [Fintype κ] in
theorem plusFamily.mix (h : plusFamily f) (M : Matrix κ ι ℂ) :
    plusFamily (mixColumns M f) :=
  fun _ => (physicalPlus n).sum_mem fun j _ => (physicalPlus n).smul_mem _ (h j)

theorem sum_partner (f : ι → Fields n) :
    gridJ physicalJ (∑ i, f i) = ∑ i, gridJ physicalJ (f i) := by
  let j : Fields n →+ Fields n :=
    ⟨⟨gridJ physicalJ,by simpa using partner_smul 0 (0:Fields n)⟩,partner_add⟩
  exact map_sum j f univ

omit [Fintype κ] in
theorem between_mixed (l a : State n) (M : Matrix κ ι ℂ) (f : ι → Fields n) (i : κ) :
    between l a (mixColumns M f i) (mixColumns M f i) =
      ∑ j, ∑ k, (conj (M i j)*M i k)*between l a (f j) (f k) := by
  change ⟪l,onKet (onKet a (gridJ physicalJ (mixColumns M f i))) (mixColumns M f i)⟫_ℂ = _
  simp only [mixColumns,sum_partner,partner_smul,Complex.conj_conj,map_sum,map_smul,
    inner_sum,inner_smul_right]
  simp only [onKet,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,inner_sum,inner_smul_right,
    Finset.mul_sum,between,mul_assoc]

theorem gram_reading (l a : State n) (M : Matrix κ ι ℂ) (f : ι → Fields n) :
    (∑ i, between l a (mixColumns M f i) (mixColumns M f i)) =
      ∑ j, ∑ k, (Mᴴ*M) j k * between l a (f j) (f k) := by
  simp_rw [between_mixed,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_comm)

theorem complete_reading [DecidableEq ι] (l a : State n) (M : Matrix κ ι ℂ)
    (N : Matrix ι ι ℂ) (r : ℝ) (p : (r:ℂ) • (1 : Matrix ι ι ℂ) = Mᴴ*M+Nᴴ*N)
    (f : ι → Fields n) :
    (∑ i, between l a (mixColumns M f i) (mixColumns M f i)) +
    (∑ i, between l a (mixColumns N f i) (mixColumns N f i)) =
    (r:ℂ) * ∑ j, between l a (f j) (f j) := by
  rw [gram_reading,gram_reading,←sum_add_distrib]
  simp_rw [←sum_add_distrib,←add_mul,←Matrix.add_apply,←p,Matrix.smul_apply,smul_eq_mul]
  simp [Matrix.one_apply,Finset.mul_sum]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.plusFamily.mix
#print axioms XuGap.MagneticGrid.Centered.sum_partner
#print axioms XuGap.MagneticGrid.Centered.between_mixed
#print axioms XuGap.MagneticGrid.Centered.gram_reading
#print axioms XuGap.MagneticGrid.Centered.complete_reading
