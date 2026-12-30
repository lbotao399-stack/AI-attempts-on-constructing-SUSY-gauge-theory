import Modes
import Diagonal
import Pair

/-! The Pauli half-overlap on the actual four-seam lattice. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.Fock
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral

section Frame
variable {I : Type} [DecidableEq I] [Fintype I] [Nonempty I]
variable (W : WilsonFrame I) (s : Safe W.H)
include s

theorem gamma_star : W.overlap * W.chir = W.chir * star W.overlap := by
  rw [WilsonFrame.overlap,star_smul,star_trivial,star_add,star_one,star_mul,
    W.chirSA.star_eq,s.polar_star.star_eq,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,add_mul,mul_add,one_mul,mul_one,mul_assoc]

theorem star_gamma : W.chir * W.overlap = star W.overlap * W.chir := by
  have h := congrArg (fun A => W.chir * A * W.chir) (gamma_star W s)
  simp only [mul_assoc,W.chirSq,mul_one] at h
  rw [← mul_assoc W.chir W.chir,W.chirSq,one_mul] at h
  exact h

theorem gw_circle :
    W.overlap + star W.overlap =
    W.overlap * star W.overlap + W.overlap * star W.overlap := by
  have h := congrArg (fun A => A * W.chir) (W.gw s)
  have cg : W.chir * (W.overlap * W.chir) = star W.overlap := by
    rw [gamma_star W s,← mul_assoc,W.chirSq,one_mul]
  simp only [add_mul,mul_assoc,W.chirSq,mul_one,cg] at h
  rw [add_comm] at h
  exact h

theorem frame_normal : star W.overlap * W.overlap = W.overlap * star W.overlap := by
  have h := congrArg (fun A => W.chir * A) (W.gw s)
  have cg : W.chir * W.overlap * W.chir = star W.overlap := by
    rw [star_gamma W s,mul_assoc,W.chirSq,mul_one]
  simp only [mul_add,← mul_assoc,W.chirSq,one_mul,cg] at h
  rw [gw_circle W s] at h
  ext i j
  have e := congrArg (fun A : Op I => A i j) h
  simp only [Matrix.add_apply,← two_mul] at e
  exact (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) e).symm

end Frame

variable {N : Side} {v : ℕ}

theorem pauli_safe (U : Bkg N) (cap : PlaqBound matter U (1/60)) :
    Safe (rotated axes U).H := by
  apply band
  intro x i j h
  rw [rotate_norm]
  exact cap x i j h

def dir (e : Site N ≃ Fin v) (U : Bkg N) : Op (Slots v) :=
  pull e (rotated axes U).overlap

def gamma (e : Site N ≃ Fin v) (U : Bkg N) : Op (Slots v) :=
  pull e (rotated axes U).chir

def massive (e : Site N ≃ Fin v) (U : Bkg N) (m : ℂ) : Op (Slots v) :=
  m • (1 : Op (Slots v)) + (1-m) • dir e U

def dim (D : Op (Slots v)) (t : ℂ) :=
  Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (D - t • 1)))

theorem pull_one (e : Site N ≃ Fin v) :
    pull e (1 : Op (Model N)) = 1 := Matrix.submatrix_one_equiv (index e)

theorem pull_add (e : Site N ≃ Fin v) (X Y : Op (Model N)) :
    pull e (X+Y) = pull e X + pull e Y := rfl

theorem pull_star (e : Site N ≃ Fin v) (X : Op (Model N)) :
    star (pull e X) = pull e (star X) := rfl

theorem actual_normal (e : Site N ≃ Fin v) (U : Bkg N) (cap : PlaqBound matter U (1/60)) :
    star (dir e U) * dir e U = dir e U * star (dir e U) := by
  rw [dir,pull_star,pull_mul,pull_mul,frame_normal _ (pauli_safe U cap)]

theorem actual_gw (e : Site N ≃ Fin v) (U : Bkg N) (cap : PlaqBound matter U (1/60)) :
    dir e U + star (dir e U) =
      dir e U * star (dir e U) + dir e U * star (dir e U) := by
  rw [dir,pull_star,pull_mul,← pull_add,← pull_add,gw_circle _ (pauli_safe U cap)]

theorem actual_chir (e : Site N ≃ Fin v) (U : Bkg N) (cap : PlaqBound matter U (1/60)) :
    gamma e U * gamma e U = 1 ∧ dir e U * gamma e U = gamma e U * star (dir e U) := by
  constructor
  · rw [gamma,pull_mul,(rotated axes U).chirSq,pull_one]
  · rw [dir,gamma,pull_star,pull_mul,pull_mul,gamma_star _ (pauli_safe U cap)]

theorem charge_dir (e : Site N ≃ Fin v) (U : Bkg N) :
    blockCharge false v * dir e U = realStart e U := by
  rw [← charge_flat e,dir,pull_mul,realStart]

theorem real_pencil (e : Site N ≃ Fin v) (U : Bkg N) (m : ℂ) :
    realMass e axes U m = blockCharge false v * massive e U m := by
  have eq : massive e U m = pull e (m • (1 : Op (Model N)) + (1-m) • (rotated axes U).overlap) := by
    rw [massive,dir,← pull_one e]
    rfl
  rw [eq,← charge_flat e,pull_mul,realMass]

theorem real_skews (e : Site N ≃ Fin v) (U : Bkg N) (cap : PlaqBound matter U (1/60)) :
    (blockCharge false v)ᵀ = -blockCharge false v ∧
    (realStart e U)ᵀ = -realStart e U := by
  constructor
  · rw [← axes_end e U]
    exact congruence_skew _ _ (end_skew e U)
  · rw [← axes_start e U cap]
    exact congruence_skew _ _ (pull_skew e (actual_skew U cap))

theorem actual_dual (e : Site N ≃ Fin v) (U : Bkg N) (cap : PlaqBound matter U (1/60)) :
    (dir e U)ᵀ * blockCharge false v = blockCharge false v * dir e U := by
  obtain ⟨hc,hs⟩ := real_skews e U cap
  rw [← charge_dir,Matrix.transpose_mul,hc,mul_neg] at hs
  exact neg_injective hs

theorem orientation (n : ℕ) (size : v = (2*n)^4) :
    pf (blockCharge false v) Finset.univ = 1 := by
  subst v
  exact original_block false n

/-- Geometric multiplicity in the original model space, before flattening. -/
def kernelDim (U : Bkg N) (a : ℂ) :=
  Module.finrank ℂ (LinearMap.ker
    (Matrix.mulVecLin ((rotated axes U).overlap - a • 1)))

theorem dim_eq (e : Site N ≃ Fin v) (U : Bkg N) (a : ℂ) :
    dim (dir e U) a = kernelDim U a := by
  let X := (rotated axes U).overlap - a • 1
  have eq : dir e U - a • 1 = pull e X := by rw [dir,← pull_one e]; rfl
  have r := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin X)
  have p := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (pull e X))
  rw [← Matrix.rank,Module.finrank_pi] at r
  rw [← Matrix.rank,Module.finrank_pi,Fintype.card_congr (index e)] at p
  have he : (pull e X).rank = X.rank := Matrix.rank_submatrix X (index e) (index e)
  rw [he] at p
  rw [dim,eq]
  exact Nat.add_left_cancel (p.trans r.symm)

#print axioms gamma_star
#print axioms star_gamma
#print axioms gw_circle
#print axioms frame_normal
#print axioms pauli_safe
#print axioms pull_one
#print axioms pull_add
#print axioms pull_star
#print axioms actual_normal
#print axioms actual_gw
#print axioms actual_chir
#print axioms charge_dir
#print axioms real_pencil
#print axioms real_skews
#print axioms actual_dual
#print axioms orientation
#print axioms dim_eq
end Actual1655.Spectral
