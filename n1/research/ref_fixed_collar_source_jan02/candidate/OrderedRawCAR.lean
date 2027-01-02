import YM.CF.Fock.Dyad
import YM.CF.Fock.Glacier
import YM.CF.Fock.Compressed
set_option autoImplicit false
noncomputable section

namespace YM.CF.Fock.RawSource
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Finset Matrix
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [LinearOrder n]

/-- Raw Majorana column L = a + J a†, with the literal charge
convention's degree correction already performed. -/
def raw (J : Op n) (i : n) : FC n := takeF i + prong put Jᵀ i

/-- One source transforms without any occupation denominator. This is
valid also on an empty, mismatched or zero-overlap occupied line. -/
lemma raw_twist (U : UNI n) (J : Op n) (i : n) :
    twist (quantU U) (raw J i) = prong (raw (congrC U J)) (cc U.val) i := by
  have hu : U.valᵀ * cc U.val = 1 := by
    have h := congrArg Matrix.transpose U.property.1
    rw [Matrix.transpose_mul,Matrix.transpose_one] at h
    exact h
  have hform : (congrC U J)ᵀ * cc U.val = U.val*Jᵀ := by
    unfold congrC
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [hu,Matrix.mul_one]
  unfold raw
  rw [map_add,twist_t]
  have hu₁ : twist (quantU U) (prong put Jᵀ i) =
      prong (prong put U.val) Jᵀ i := by
    unfold prong
    simp only [map_sum,twist_scalar,twist_p]
    rfl
  rw [hu₁,prong_ply]
  -- Rewrite the RHS linear combination without changing ordered labels.
  have hr : prong (fun j=>takeF j+prong put (congrC U J)ᵀ j) (cc U.val) i =
      prong takeF (cc U.val) i +
        prong (prong put (congrC U J)ᵀ) (cc U.val) i := by
    unfold prong
    simp only [smul_add,Finset.sum_add_distrib]
  rw [hr,prong_ply,hform]

/-- Exact transport of any ordered monomial; no reordering of the marked
sources and no finite-heat approximation. -/
lemma ordered_raw_twist (U : UNI n) (J : Op n) (w : List n) :
    twist (quantU U) ((w.map (raw J)).prod) =
      (w.map (prong (raw (congrC U J)) (cc U.val))).prod := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [List.map_cons,List.prod_cons,map_mul,raw_twist,ih]

end YM.CF.Fock.RawSource
