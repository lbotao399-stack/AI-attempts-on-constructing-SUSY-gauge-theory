import LossReturn

/-!
# The exact placement average and the mixed projection residual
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
variable {ι κ τ α : Type} [Fintype α] [Nonempty α]
omit [Nonempty α] in
theorem meanRows.sub (M N : α → Matrix κ ι ℂ) :
    meanRows (fun q => M q - N q) = meanRows M - meanRows N := by
  rw [meanRows,meanRows,meanRows,Finset.sum_sub_distrib,smul_sub]

omit [Nonempty α] in
theorem meanRows.add (M N : α → Matrix κ ι ℂ) :
    meanRows (fun q => M q + N q) = meanRows M + meanRows N := by
  rw [meanRows,meanRows,meanRows,Finset.sum_add_distrib,smul_add]

omit [Nonempty α] in
theorem meanRows.scale (s : ℂ) (M : α → Matrix κ ι ℂ) :
    meanRows (fun q => s • M q) = s • meanRows M := by
  rw [meanRows,meanRows,←Finset.smul_sum,smul_comm]

omit [Nonempty α] in
theorem meanRows.star (M : α → Matrix κ ι ℂ) :
    meanRows (fun q => (M q)ᴴ) = (meanRows M)ᴴ := by
  simp [meanRows,Matrix.conjTranspose_sum]

omit [Nonempty α] in
theorem meanRows.left [Fintype κ] (M : α → Matrix κ ι ℂ) (N : Matrix τ κ ℂ) :
    meanRows (fun q => N * M q) = N * meanRows M := by
  rw [meanRows,meanRows,Matrix.mul_smul,Matrix.mul_sum]

omit [Nonempty α] in
theorem meanRows.right [Fintype κ] (M : α → Matrix τ κ ℂ) (N : Matrix κ ι ℂ) :
    meanRows (fun q => M q * N) = meanRows M * N := by
  rw [meanRows,meanRows,Matrix.smul_mul,Matrix.sum_mul]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {r : ℝ} {P : α → Matrix κ ι ℂ}

def rowResidual (r : ℝ) (P Y : Matrix κ ι ℂ) :=
  (r:ℂ) • (1 : Matrix ι ι ℂ) - Pᴴ * Y

theorem rowResidual.product (M Y : Matrix κ ι ℂ) (p : scaledRows M r) :
    (rowResidual r M Y)ᴴ * rowResidual r M Y =
      (r:ℂ) • ((r:ℂ) • (1 : Matrix ι ι ℂ) - Mᴴ * Y - Yᴴ * M + Yᴴ*Y) := by
  unfold scaledRows at p
  simp only [rowResidual,conjTranspose_sub,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  rw [Matrix.mul_assoc Yᴴ,←Matrix.mul_assoc M,p,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  simp only [smul_add,smul_sub]
  abel

theorem rowResidual.mean (p : ∀ q, scaledRows (P q) r) (Y : Matrix κ ι ℂ) :
    meanRows (fun q => (rowResidual r (P q) Y)ᴴ * rowResidual r (P q) Y) =
      (r:ℂ) • ((r:ℂ) • (1 : Matrix ι ι ℂ) - (meanRows P)ᴴ * meanRows P +
        (Y - meanRows P)ᴴ * (Y - meanRows P)) := by
  simp_rw [fun q => rowResidual.product (P q) Y (p q)]
  rw [meanRows.scale,meanRows.add,meanRows.sub,meanRows.sub,mean_const,mean_const,
    meanRows.right,meanRows.left,meanRows.star,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub]
  congr 1
  abel

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.meanRows.sub
#print axioms XuGap.MagneticGrid.Centered.meanRows.add
#print axioms XuGap.MagneticGrid.Centered.meanRows.scale
#print axioms XuGap.MagneticGrid.Centered.meanRows.star
#print axioms XuGap.MagneticGrid.Centered.meanRows.left
#print axioms XuGap.MagneticGrid.Centered.meanRows.right
#print axioms XuGap.MagneticGrid.Centered.rowResidual.product
#print axioms XuGap.MagneticGrid.Centered.rowResidual.mean

/-!
# Contracting a Hermitian matrix with the original charged trace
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
def traceRead (a : State n) (f : ι → Fields n) (g : κ → Fields n) :
    Matrix ι ι ℂ →ₗ[ℝ] ℝ where
  toFun M := ∑ j, ∑ i, ∑ k, (M i k * between (plusKet n) (createPair (g j) a) (f i) (f k)).re
  map_add' M N := by simp only [Matrix.add_apply,add_mul,Complex.add_re,sum_add_distrib]
  map_smul' t M := by
    simp only [Matrix.smul_apply,RingHom.id_apply,Complex.real_smul,mul_assoc,
      Complex.re_ofReal_mul,smul_eq_mul,Finset.mul_sum]

theorem traceRead.gram (a : State n) (f : ι → Fields n) (g : κ → Fields n) (A : Matrix τ ι ℂ) :
    traceRead a f g (Aᴴ*A) = sumProbe (mixColumns A f) g a := by
  rw [sumProbe.eval,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h := congrArg Complex.re (gram_reading (plusKet n) (createPair (g j) a) A f)
  simp only [Complex.re_sum] at h
  exact h.symm

theorem traceRead.one [DecidableEq ι] (a : State n) (f : ι → Fields n) (g : κ → Fields n) :
    traceRead a f g 1 = sumProbe f g a := by
  have h : mixColumns (1 : Matrix ι ι ℂ) f = f := by ext i; simp [mixColumns,Matrix.one_apply]
  simpa only [conjTranspose_one,Matrix.one_mul,h] using traceRead.gram a f g (1:Matrix ι ι ℂ)

theorem traceRead.scale (a : State n) (f : ι → Fields n) (g : κ → Fields n) (r : ℝ)
    (B : Matrix ι ι ℂ) : traceRead a f g ((r:ℂ) • B) = r * traceRead a f g B := by
  have e : (r:ℂ) • B = r • B := by ext; simp [Complex.real_smul]
  rw [e,map_smul,smul_eq_mul]

variable {α : Type} [Fintype α]

theorem traceRead.mean (a : State n) (f : ι → Fields n) (g : κ → Fields n)
    (B : α → Matrix ι ι ℂ) : traceRead a f g (meanRows B) =
      (Fintype.card α:ℝ)⁻¹ * ∑ q, traceRead a f g (B q) := by
  rw [meanRows,←Complex.ofReal_natCast,←Complex.ofReal_inv,traceRead.scale,map_sum]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.traceRead.gram
#print axioms XuGap.MagneticGrid.Centered.traceRead.one
#print axioms XuGap.MagneticGrid.Centered.traceRead.scale
#print axioms XuGap.MagneticGrid.Centered.traceRead.mean
