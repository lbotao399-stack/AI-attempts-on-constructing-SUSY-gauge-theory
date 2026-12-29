import LocalFour

/-!
# The exact block rotation including the branch with a failed guard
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
variable {x y f g u v w : Fields n}

open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {H : Matrix ι ι ℂ}

def spinTurn (H : Matrix ι ι ℂ) := (1-H)⁻¹ * (1+H)

theorem minus_gram (h : Hᴴ = -H) : (1-H)*(1-H)ᴴ = 1 + H * Hᴴ := by
  rw [conjTranspose_sub,conjTranspose_one,h,sub_neg_eq_add,sub_mul,one_mul,
    Matrix.mul_add,mul_one,mul_neg]
  abel

theorem plus_gram (h : Hᴴ = -H) : (1+H)*(1+H)ᴴ = 1 + H * Hᴴ := by
  simpa using minus_gram (H:=-H) (by rw [conjTranspose_neg,h])

theorem spin_inverse (h : Hᴴ = -H) : IsUnit (1-H).det := by
  have p : (1+H*Hᴴ).PosDef := PosDef.add_posSemidef PosDef.one (posSemidef_self_mul_conjTranspose H)
  rw [←minus_gram h] at p
  have q := p.isUnit
  rw [isUnit_iff_isUnit_det,det_mul] at q
  exact isUnit_of_mul_isUnit_left q

theorem spin_unitary (h : Hᴴ = -H) : spinTurn H * (spinTurn H)ᴴ = 1 := by
  have e := nonsing_inv_mul _ (spin_inverse h)
  have f : (1-H)ᴴ * ((1-H)⁻¹)ᴴ = 1 := by
    rw [←conjTranspose_mul,e,conjTranspose_one]
  rw [spinTurn,conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (1+H),
    plus_gram h,←minus_gram h,Matrix.mul_assoc (1-H),f,mul_one,e]

theorem spin_unitary_both (h : Hᴴ = -H) : (spinTurn H)ᴴ * spinTurn H = 1 :=
  mul_eq_one_comm.mp (spin_unitary h)

theorem spin_zero : spinTurn (0 : Matrix ι ι ℂ) = 1 := by simp [spinTurn]

def rotateBlock (J Δ : Matrix ι κ ℂ) := (1/2:ℂ) • (Δ * Jᴴ - J * Δᴴ)

omit [Fintype ι] [DecidableEq ι] in
theorem rotate_skew (J Δ : Matrix ι κ ℂ) : (rotateBlock J Δ)ᴴ = -rotateBlock J Δ := by
  rw [rotateBlock,conjTranspose_smul,conjTranspose_sub,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose,←smul_neg,neg_sub]
  simp

omit [DecidableEq ι] in
theorem rotate_constant [DecidableEq κ] (J Δ : Matrix ι κ ℂ)
    (e : Jᴴ * J = 1) (v : Jᴴ * Δ = 0) :
    (rotateBlock J Δ) * J = (1/2:ℂ) • Δ := by
  have f : Δᴴ*J = 0 := by
    simpa using congrArg Matrix.conjTranspose v
  rw [rotateBlock,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc,e,Matrix.mul_one,
    Matrix.mul_assoc,f,Matrix.mul_zero,sub_zero]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.minus_gram
#print axioms XuGap.MagneticGrid.Centered.plus_gram
#print axioms XuGap.MagneticGrid.Centered.spin_inverse
#print axioms XuGap.MagneticGrid.Centered.spin_unitary
#print axioms XuGap.MagneticGrid.Centered.spin_unitary_both
#print axioms XuGap.MagneticGrid.Centered.spin_zero
#print axioms XuGap.MagneticGrid.Centered.rotate_skew
#print axioms XuGap.MagneticGrid.Centered.rotate_constant

/-!
# Each rotation stays in its own block and Weyl space, including its inverse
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
variable {x y f g u v w : Fields n}

open Matrix
variable {ι κ σ δ : Type} {g : ι → δ} {k : κ → δ} {l : σ → δ}
    {A B : Matrix ι κ ℂ}

def onBlocks (g : ι → δ) (k : κ → δ) (A : Matrix ι κ ℂ) :=
  ∀ i j, A i j ≠ 0 → g i = k j

theorem onBlocks.sub (p : onBlocks g k A) (q : onBlocks g k B) : onBlocks g k (A-B) := by
  intro i j e
  by_contra v
  exact e (by rw [Matrix.sub_apply,not_not.mp (mt (p i j) v),not_not.mp (mt (q i j) v),sub_zero])

theorem onBlocks.add (p : onBlocks g k A) (q : onBlocks g k B) : onBlocks g k (A+B) := by
  intro i j e
  by_contra v
  exact e (by rw [Matrix.add_apply,not_not.mp (mt (p i j) v),not_not.mp (mt (q i j) v),add_zero])

theorem onBlocks.smul (p : onBlocks g k A) (a : ℂ) : onBlocks g k (a • A) := by
  intro i j e
  rw [Matrix.smul_apply,smul_eq_mul] at e
  exact p i j (right_ne_zero_of_mul e)

theorem onBlocks.adjoint (p : onBlocks g k A) : onBlocks k g Aᴴ := by
  intro j i e
  exact (p i j (fun a => e (by rw [conjTranspose_apply,a,star_zero]))).symm

theorem onBlocks.mul [Fintype κ] {C : Matrix κ σ ℂ} (p : onBlocks g k A)
    (q : onBlocks k l C) : onBlocks g l (A*C) := by
  intro i j e
  rw [mul_apply] at e
  obtain ⟨u,_,v⟩ := exists_ne_zero_of_sum_ne_zero e
  exact (p i u (left_ne_zero_of_mul v)).trans (q u j (right_ne_zero_of_mul v))

variable [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

omit [Fintype ι] in
theorem onBlocks.one (g : ι → δ) : onBlocks g g (1 : Matrix ι ι ℂ) := by
  intro i j e
  by_cases h : i=j
  · exact congrArg g h
  exact (e (Matrix.one_apply_ne h)).elim

theorem onBlocks.inverse (p : onBlocks g g H) (a : IsUnit H.det) :
    onBlocks g g H⁻¹ := by
  classical
  intro i j e
  let f : ι → ℂ := fun x => if g x = g i then 1 else 0
  have w : H * Matrix.diagonal f = Matrix.diagonal f * H := by
    ext u v
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases b : H u v = 0
    · rw [b,zero_mul,mul_zero]
    simp only [f,p u v b,mul_comm]
  have t : Matrix.diagonal f * H⁻¹ = H⁻¹ * Matrix.diagonal f := by
    calc
      _ = H⁻¹ * (H * Matrix.diagonal f) * H⁻¹ := by rw [nonsing_inv_mul_cancel_left _ _ a]
      _ = _ := by rw [w,Matrix.mul_assoc,mul_nonsing_inv_cancel_right _ _ a]
  have u := congrArg (fun K : Matrix ι ι ℂ => K i j) t
  change (Matrix.diagonal f * H⁻¹) i j = (H⁻¹ * Matrix.diagonal f) i j at u
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at u
  by_contra v
  simp [f,Ne.symm v,e] at u

theorem onBlocks.turn (p : onBlocks g g H) (a : Hᴴ = -H) : onBlocks g g (spinTurn H) :=
  (((onBlocks.one g).sub p).inverse (spin_inverse a)).mul ((onBlocks.one g).add p)

theorem onBlocks.block [Fintype κ] (p : onBlocks g k A) (q : onBlocks g k B) :
    onBlocks g g (spinTurn (rotateBlock A B)) :=
  (((q.mul p.adjoint).sub (p.mul q.adjoint)).smul _).turn (rotate_skew _ _)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.onBlocks.sub
#print axioms XuGap.MagneticGrid.Centered.onBlocks.add
#print axioms XuGap.MagneticGrid.Centered.onBlocks.smul
#print axioms XuGap.MagneticGrid.Centered.onBlocks.adjoint
#print axioms XuGap.MagneticGrid.Centered.onBlocks.mul
#print axioms XuGap.MagneticGrid.Centered.onBlocks.one
#print axioms XuGap.MagneticGrid.Centered.onBlocks.inverse
#print axioms XuGap.MagneticGrid.Centered.onBlocks.turn
#print axioms XuGap.MagneticGrid.Centered.onBlocks.block

/-!
# Mean subtraction, the exact tangent, and both orientations of the Cayley factor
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
variable {x y f g u v w : Fields n}

open Matrix
variable {ι κ δ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {g : ι → δ} {k : κ → δ}
    {J X : Matrix ι κ ℂ}

def centerBlock (J X : Matrix ι κ ℂ) := X - J * (Jᴴ * X)

omit [DecidableEq ι] in
theorem center_perp (h : Jᴴ * J = 1) (X : Matrix ι κ ℂ) :
    Jᴴ * centerBlock J X = 0 := by
  rw [centerBlock,Matrix.mul_sub,←Matrix.mul_assoc,h,Matrix.one_mul,sub_self]

omit [DecidableEq ι] [DecidableEq κ] in
theorem onBlocks.center (p : onBlocks g k J) (q : onBlocks g k X) :
    onBlocks g k (centerBlock J X) :=
  q.sub (p.mul (p.adjoint.mul q))

def correctFine (J X : Matrix ι κ ℂ) := (spinTurn (rotateBlock J (centerBlock J X)))ᴴ

omit [DecidableEq κ] in
theorem correctFine.unit (J X : Matrix ι κ ℂ) : scaledRows (correctFine J X) 1 := by
  rw [scaledRows,correctFine,conjTranspose_conjTranspose,Complex.ofReal_one,one_smul]
  exact spin_unitary_both (rotate_skew _ _)

omit [DecidableEq κ] in
theorem onBlocks.correctFine (p : onBlocks g k J) (q : onBlocks g k X) :
    onBlocks g g (correctFine J X) := (p.block (p.center q)).adjoint

omit [DecidableEq κ] in
theorem correctFine.zero (J : Matrix ι κ ℂ) : correctFine J 0 = 1 := by
  simp [correctFine,centerBlock,rotateBlock,spin_zero]

omit [DecidableEq ι] in
theorem mean_cancels (h : Jᴴ * J = 1) (Y : Matrix κ κ ℂ) :
    centerBlock J (J*Y) = 0 := by
  rw [centerBlock,←Matrix.mul_assoc Jᴴ,h,Matrix.one_mul,sub_self]

theorem constant_fixed (h : Jᴴ * J = 1) (Y : Matrix κ κ ℂ) :
    correctFine J (J*Y) = 1 := by
  rw [correctFine,mean_cancels h]
  simp [rotateBlock,spin_zero]

theorem correctFine.direction (h : Jᴴ * J = 1) (X : Matrix ι κ ℂ) :
    (1 - rotateBlock J (centerBlock J X)) * ((correctFine J X)ᴴ * J - J) =
      centerBlock J X := by
  let H := rotateBlock J (centerBlock J X)
  have a : H * J = (1/2:ℂ) • centerBlock J X := rotate_constant J _ h (center_perp h X)
  change (1-H) * (((spinTurn H)ᴴ)ᴴ * J - J) = _
  rw [conjTranspose_conjTranspose,Matrix.mul_sub,←Matrix.mul_assoc,spinTurn,
    Matrix.mul_nonsing_inv_cancel_left _ _ (spin_inverse (rotate_skew _ _)),
    Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,a]
  have e : (1/2:ℂ) • centerBlock J X + (1/2:ℂ) • centerBlock J X = centerBlock J X := by
    rw [←add_smul,show (1/2:ℂ)+1/2=1 by norm_num,one_smul]
  rw [add_sub_sub_cancel,e]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.center_perp
#print axioms XuGap.MagneticGrid.Centered.onBlocks.center
#print axioms XuGap.MagneticGrid.Centered.correctFine.unit
#print axioms XuGap.MagneticGrid.Centered.onBlocks.correctFine
#print axioms XuGap.MagneticGrid.Centered.correctFine.zero
#print axioms XuGap.MagneticGrid.Centered.mean_cancels
#print axioms XuGap.MagneticGrid.Centered.constant_fixed
#print axioms XuGap.MagneticGrid.Centered.correctFine.direction
