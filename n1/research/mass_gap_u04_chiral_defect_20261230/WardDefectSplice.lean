import XuGap.WardDefectEnergy

/-!
# One contraction on the kernel and another on its orthogonal complement

No loss per column is needed. The two sets of input directions are
orthogonal even though the corresponding outputs need not be.
-/

noncomputable section
open scoped Matrix
open XuGap.WardGram
namespace XuGap.WardDefect

variable {J : Type*} [Fintype J] [DecidableEq J] (A D P : Matrix J J ℂ)

def small (A : Matrix J J ℂ) : Prop := ∀ Z : Matrix J J ℂ, energy (A * Z) ≤ energy Z

def splice := A * (1-P) + D * P

theorem energy_splice (ha : small A) (hd : small D)
    (hs : Pᴴ = P) (hh : P * P = P) (R : Matrix J J ℂ) (hr : R * P = P)
    (hr' : P * R = P) :
    energy (splice A D P * R) ≤ energy R := by
  have h : (R-P) * Pᴴ = 0 := by rw [hs,Matrix.sub_mul,hr,hh,sub_self]
  have hf : A * (R-P) * (D * P)ᴴ = 0 := by
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc A (R-P),
      h,Matrix.mul_zero,Matrix.zero_mul]
  rw [splice,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc D,Matrix.sub_mul,
    Matrix.one_mul,hr',split_columns _ _ hf]
  have he := split_columns _ _ h
  rw [sub_add_cancel] at he
  exact (add_le_add (ha (R-P)) (hd P)).trans_eq he.symm

theorem splice_shrink (M S : Matrix J J ℂ) (t : ℝ) (ha : A = M + (t:ℂ) • D)
    (hh : P * P = P) (hm : S * M * P = 0) :
    S * splice A D P * (1-P+(t:ℂ) • P) = S * A := by
  have hc : S * A * P = (t:ℂ) • (S * D * P) := by
    rw [ha,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,hm,zero_add]
  have hv : S * splice A D P * P = S * D * P := by
    rw [splice,Matrix.mul_assoc,Matrix.add_mul,Matrix.mul_assoc,Matrix.sub_mul,
      Matrix.one_mul,hh,sub_self,Matrix.mul_zero,zero_add,Matrix.mul_assoc D,
      hh,Matrix.mul_assoc]
  rw [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,hv,
    splice,Matrix.mul_add,← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,hc,
    ← Matrix.mul_assoc S D P]
  abel

#print axioms XuGap.WardDefect.small
#print axioms XuGap.WardDefect.splice
#print axioms XuGap.WardDefect.energy_splice
#print axioms XuGap.WardDefect.splice_shrink

end XuGap.WardDefect
