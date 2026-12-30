import TwistLift
import TwistTriangle

/-! Forward shear on direction 3. The commutation of directions 1 and 3 preserves the period. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def TriangleRelations (P : Axis → Op I) (q : ℂ) : Prop :=
    P 0 * P 1 = q • (P 1 * P 0) ∧ P 0 * P 2 = q • (P 2 * P 0) ∧
    P 3 * P 0 = q • (P 0 * P 3) ∧ P 2 * P 3 = q • (P 3 * P 2) ∧
    Commute (P 1) (P 2) ∧ Commute (P 1) (P 3)

def triReduce (P : Axis → Op I) (i : Axis) :=
  if i = 3 then P 1 * P 3 else P i

theorem tri_reduce_rel (P : Axis → Op I) (q : ℂ) (h : TriangleRelations P q) :
    TwistRelations (triReduce P) q := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  refine ⟨a,b,?_,?_,e,(Commute.refl _).mul_right f⟩
  · change P 2 * (P 1 * P 3) = q • (P 1 * P 3 * P 2)
    rw [← mul_assoc,← e.eq,mul_assoc,d,mul_smul_comm,mul_assoc]
  · change P 0 * (P 1 * P 3) = P 1 * P 3 * P 0
    rw [← mul_assoc,a,smul_mul_assoc,mul_assoc,mul_assoc,c,mul_smul_comm]

theorem tri_reduce_unit (P : Axis → Op I) (pu : ∀ i, P i ∈ unitary (Op I)) (i : Axis) :
    triReduce P i ∈ unitary (Op I) := by
  unfold triReduce
  split
  · exact (unitary _).mul_mem (pu 1) (pu 3)
  exact pu i

theorem tri_reduce_period (P : Axis → Op I) (m : ℕ) (pc : ∀ i, P i^m = 1)
    (h : Commute (P 1) (P 3)) (i : Axis) : triReduce P i ^ m = 1 := by
  unfold triReduce
  split
  · rw [h.mul_pow,pc,pc,mul_one]
  exact pc i

theorem triangle_site_weyl (N : Side) (α : Axis → ℝ) :
    TriangleRelations (siteHop (N:=N) (angle triangleLabel α) (0,0)) (thetaQ (fluxAngle N)) := by
  have h := triangle_weyl N α
  simp only [firstLine,Commute,SemiconjBy,line_site_hop,op_kron_mul,mul_one,
    ← Matrix.smul_kronecker] at h
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨site_tensor_injective _ _ a,site_tensor_injective _ _ b,
    site_tensor_injective _ _ c,site_tensor_injective _ _ d,
    site_tensor_injective _ _ e,site_tensor_injective _ _ f⟩

theorem triangle_equiv (N : Side) (n : ℕ) (even : N.val = 2*n) :
    let P := untriangle (firstLine N triangleLabel 0)
    let M := firstLine N (pairedLabel .direct) 0
    ∃ X : Op (LineSite N), X ∈ unitary (Op (LineSite N)) ∧
      (∀ i, (untwist P).T i * X = X * M.T i) ∧
      (∀ i, P.gamma i * X = X * M.gamma i) ∧ P.chir * X = X * M.chir ∧
      (untwist P).H * X = X * M.H := by
  let A := siteHop (N:=N) (angle triangleLabel 0) (0,0)
  have r := triangle_site_weyl N 0
  have e : Commute (A 1) (A 3) := r.2.2.2.2.2
  apply twist_lift n even (triReduce A) (tri_reduce_unit _ (site_unitary _ _))
    (tri_reduce_period A _ (site_period n even triangleLabel) e)
    (tri_reduce_rel _ _ r) (untriangle (firstLine N triangleLabel 0))
  · intro i
    rw [untriangle_T,triReduce]
    split <;> simp only [firstLine,line_site_hop,op_kron_mul,mul_one,A]
  · intro i; rfl
  rfl

#print axioms tri_reduce_rel
#print axioms tri_reduce_unit
#print axioms tri_reduce_period
#print axioms triangle_site_weyl
#print axioms triangle_equiv
end Actual1655.EvenFlux
