import TwistReduce

/-! Undo the shears after comparing two signed site systems with identical commutation tables. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem twist_recover (V C X A B : Op I) (h : V ∈ unitary (Op I))
    (v : V * X = X * A) (s : star V * C * X = X * B) :
    C * X = X * (A * B) := by
  rw [← mul_assoc X A,← v,mul_assoc,← s,← mul_assoc,← mul_assoc,h.2,one_mul]

theorem path_change {N : Side} (n : ℕ) (even : N.val = 2*n)
    (P Q : Axis → Op (Site N))
    (pu : ∀ i, P i ∈ unitary (Op (Site N))) (qu : ∀ i, Q i ∈ unitary (Op (Site N)))
    (pc : ∀ i, P i^(N.val^2) = 1) (qc : ∀ i, Q i^(N.val^2) = 1)
    (pr : TwistRelations P (thetaQ (fluxAngle N)))
    (qr : TwistRelations Q (thetaQ (fluxAngle N))) :
    ∃ W : Op (Site N), W ∈ unitary (Op (Site N)) ∧ ∀ i, P i * W = W * Q i := by
  obtain ⟨B,b,bu,bv,bs,bt⟩ := twist_site N n even P pu pc pr
  obtain ⟨D,d,du,dv,ds,dt⟩ := twist_site N n even Q qu qc qr
  have bc := twist_recover _ _ _ _ _ (pu 1) bv bs
  have dc := twist_recover _ _ _ _ _ (qu 1) dv ds
  refine ⟨B * Dᴴ,twist_unit B D b.2 d.1,?_⟩
  intro i
  fin_cases i
  · exact twist_transport B D d.2 d.1 _ _ _ bu du
  · exact twist_transport B D d.2 d.1 _ _ _ bv dv
  · exact twist_transport B D d.2 d.1 _ _ _ bc dc
  · exact twist_transport B D d.2 d.1 _ _ _ bt dt

theorem triangle_change {N : Side} (n : ℕ) (even : N.val = 2*n)
    (P Q : Axis → Op (Site N))
    (pu : ∀ i, P i ∈ unitary (Op (Site N))) (qu : ∀ i, Q i ∈ unitary (Op (Site N)))
    (pc : ∀ i, P i^(N.val^2) = 1) (qc : ∀ i, Q i^(N.val^2) = 1)
    (pr : TriangleRelations P (thetaQ (fluxAngle N)))
    (qr : TriangleRelations Q (thetaQ (fluxAngle N))) :
    ∃ W : Op (Site N), W ∈ unitary (Op (Site N)) ∧ ∀ i, P i * W = W * Q i := by
  obtain ⟨X,hx,act⟩ := path_change n even (triReduce P) (triReduce Q)
    (tri_reduce_unit _ pu) (tri_reduce_unit _ qu)
    (tri_reduce_period _ _ pc pr.2.2.2.2.2) (tri_reduce_period _ _ qc qr.2.2.2.2.2)
    (tri_reduce_rel _ _ pr) (tri_reduce_rel _ _ qr)
  refine ⟨X,hx,?_⟩
  intro i
  by_cases h : i = 3
  · subst i
    have v : P 1 * X = X * Q 1 := act 1
    have t : P 1 * P 3 * X = X * (Q 1 * Q 3) := act 3
    rw [← mul_assoc X,← v] at t
    have r := congrArg (fun A => star (P 1) * A) t
    simpa only [← mul_assoc,(pu 1).1,one_mul] using r
  simpa only [triReduce,if_neg h] using act i

#print axioms twist_recover
#print axioms path_change
#print axioms triangle_change
end Actual1655.EvenFlux
