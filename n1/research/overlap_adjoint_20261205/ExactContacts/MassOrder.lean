import ExactContacts.VacuumSize
import ExactContacts.KernelCap

/-!
# Monotone Pfaffian magnitudes by comparison of the two Gram matrices
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {A B C : Matrix I I ℂ}

theorem compare_square (c : IsUnit C) (t : Cᴴ * C = Aᴴ * A + Bᴴ * B) :
    ‖A.det‖ ≤ ‖C.det‖ := by
  have g := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp c)
  have w : (A * C⁻¹)ᴴ * (A * C⁻¹) + (B * C⁻¹)ᴴ * (B * C⁻¹) = 1 := by
    have h := congrArg (fun X => C⁻¹ᴴ * X * C⁻¹) t
    change C⁻¹ᴴ * (Cᴴ*C) * C⁻¹ = C⁻¹ᴴ * (Aᴴ*A+Bᴴ*B) * C⁻¹ at h
    rw [←Matrix.mul_assoc,←Matrix.conjTranspose_mul,g,Matrix.conjTranspose_one,one_mul,g,
      Matrix.mul_add,Matrix.add_mul] at h
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using h.symm
  have e := projected_bound (sub_eq_of_eq_add' w.symm)
  have d : A = A * C⁻¹ * C := by
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det C).mp c),mul_one]
  calc
    _ = ‖(A*C⁻¹).det‖ * ‖C.det‖ := by rw [← norm_mul,← Matrix.det_mul,←d]
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) e

variable (w : Balanced A)
include w

theorem mass_metric (m : ℝ) :
    (deformed A m)ᴴ * deformed A m =
      Aᴴ*A + ((m:ℂ)^2) • ((1-A)ᴴ*(1-A)) := by
  have h : Aᴴ*(1-A) + (1-A)ᴴ*A = 0 := w
  rw [deformed,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,←sq]
  have a := congrArg ((m:ℂ) • ·) h
  dsimp only at a
  rw [smul_add,smul_zero] at a
  rw [add_assoc,← add_assoc (_ • _) (_ • _),a,zero_add]

theorem compare_mass {m t : ℝ} (h : t^2 ≤ m^2) (z : IsUnit (deformed A m)) :
    ‖(deformed A t).det‖ ≤ ‖(deformed A m).det‖ := by
  let x := Real.sqrt (m^2-t^2)
  refine compare_square (B:=(x:ℂ) • (1-A)) z ?_
  rw [mass_metric w,mass_metric w,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ←sq,← Complex.ofReal_pow x,show x^2 = m^2-t^2 from Real.sq_sqrt (sub_nonneg.mpr h),
    Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_pow,sub_smul]
  abel

end ExactContacts.Marked
