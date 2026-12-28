import XuGap.RealStarMaps

/-!
# The real structure on full Majorana spinors

Use a conjugate-linear symmetry with square minus the identity.
The matrices commuting with this symmetry are stable under the
operations in the Wilson stencil and the spectral sign.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

theorem barBlock_bar {S : Type*} (A : CBlock S) : barBlock (barBlock A) = A := by
  ext i j
  simp [barBlock]

theorem barBlock_star_transpose {S : Type*} (A : CBlock S) : barBlock (star A) = Aᵀ := by
  ext i j
  change star (star (A j i)) = A j i
  rw [star_star]

variable {S : Type*} [Fintype S] [DecidableEq S] {K A B : CBlock S}

def respectsJ (K A : CBlock S) : Prop := A * K = K * barBlock A

theorem respectsJ.one (K : CBlock S) : respectsJ K 1 := by
  rw [respectsJ, barBlock_one, one_mul, mul_one]

omit [DecidableEq S] in
theorem respectsJ.add (ha : respectsJ K A) (hb : respectsJ K B) : respectsJ K (A + B) := by
  unfold respectsJ at *
  rw [barBlock_add, add_mul, mul_add, ha, hb]

omit [DecidableEq S] in
theorem respectsJ.neg (ha : respectsJ K A) : respectsJ K (-A) := by
  unfold respectsJ at *
  rw [barBlock_neg, neg_mul, mul_neg, ha]

omit [DecidableEq S] in
theorem respectsJ.sub (ha : respectsJ K A) (hb : respectsJ K B) : respectsJ K (A - B) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

omit [DecidableEq S] in
theorem respectsJ.mul (ha : respectsJ K A) (hb : respectsJ K B) : respectsJ K (A * B) := by
  unfold respectsJ at *
  rw [barBlock_mul, mul_assoc, hb, ← mul_assoc A, ha, mul_assoc]

theorem respectsJ.scale (ha : respectsJ K A) (t : ℝ) : respectsJ K (t • A) := by
  unfold respectsJ at *
  rw [barBlock_real, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ha]

theorem respectsJ.adjoint (ha : respectsJ K A) (hk : K ∈ unitary _) :
    respectsJ K (star A) := by
  unfold respectsJ at *
  have h := congrArg star ha
  rw [StarMul.star_mul, StarMul.star_mul, ← barBlock_star] at h
  calc
    _ = K * (star K * star A) * K := by
      rw [← mul_assoc, unitary.mul_star_self_of_mem hk, one_mul]
    _ = _ := by rw [h, mul_assoc, mul_assoc, unitary.star_mul_self_of_mem hk, mul_one]

theorem respectsJ.polar (ha : respectsJ K A) (hk : K ∈ unitary _)
    (hs : IsSelfAdjoint A) : respectsJ K (polarSign A) := by
  have hb : IsSelfAdjoint (barBlock A) := by
    rw [isSelfAdjoint_iff, ← barBlock_star, hs.star_eq]
  rw [respectsJ, polarSign_bar A hs]
  exact polarSign_intertwine hk hb ha

theorem respectsJ.transpose (ha : respectsJ K A) (hk : K ∈ unitary _)
    (hr : barBlock K = K) : Aᵀ * K = K * star A := by
  have hs := ha.adjoint hk
  unfold respectsJ at hs
  have he := congrArg barBlock hs
  rwa [barBlock_mul, barBlock_mul, barBlock_bar, hr, barBlock_star_transpose] at he

end XuGap

#print axioms XuGap.barBlock_bar
#print axioms XuGap.barBlock_star_transpose
#print axioms XuGap.respectsJ.one
#print axioms XuGap.respectsJ.add
#print axioms XuGap.respectsJ.neg
#print axioms XuGap.respectsJ.sub
#print axioms XuGap.respectsJ.mul
#print axioms XuGap.respectsJ.scale
#print axioms XuGap.respectsJ.adjoint
#print axioms XuGap.respectsJ.polar
#print axioms XuGap.respectsJ.transpose
