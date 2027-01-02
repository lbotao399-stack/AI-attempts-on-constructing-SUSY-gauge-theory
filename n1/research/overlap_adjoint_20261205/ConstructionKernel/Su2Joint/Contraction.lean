import Su2Joint.Expansion

/-! The complete Gaussian bound sums over contracted subsets through one row at a time. It has no factorial and is independent of the total number of rows. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra
variable {I J : Type} [NeZero n] (e : Even n) (s : Size J)
  (A : Test I →ₗ[ℂ] Split n J)

include e

theorem expansion_cost {d k : ℕ} (f : Fin k → Test (Slot n)) (g : Fin d → Test I) :
    exterior s (expectation n J (selectedNoise J f * ExteriorAlgebra.map A (blade g))) ≤
      (∏ i, len (f i)) * ∏ i, (len (A (g i)).1 + s.cost (A (g i)).2) := by
  induction d generalizing k with
  | zero =>
    rw [blade_nil,map_one,mul_one,Fin.prod_univ_zero,mul_one]
    exact center_cost J e s f
  | succ d ih =>
    rw [blade_head,map_mul (ExteriorAlgebra.map A),gen,ExteriorAlgebra.map_apply_ι]
    apply (split_cost _ _ _ _).trans
    have b := add_le_add (ih (Fin.snoc f (A (g 0)).1) (fun i => g i.succ))
      (mul_le_mul_of_nonneg_left (ih f (fun i => g i.succ)) (s.nonneg (A (g 0)).2))
    refine b.trans_eq ?_
    rw [Fin.prod_univ_castSucc,Fin.prod_univ_succ (fun i => len (A (g i)).1 + s.cost (A (g i)).2)]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    ring

def gaussianMap (B : Test I →ₗ[ℂ] Split n J) : Bra I →ₗ[ℂ] Bra J :=
  (expectation n J).comp (ExteriorAlgebra.map B).toLinearMap

theorem wedge_cost {d : ℕ} (g : Fin d → Test I) :
    exterior s (gaussianMap A (blade g)) ≤ ∏ i, (len (A (g i)).1 + s.cost (A (g i)).2) := by
  have h := expansion_cost e s A (fun i : Fin 0 => i.elim0) g
  rw [prefix_empty,one_mul,Finset.univ_eq_empty,Finset.prod_empty,one_mul] at h
  exact h

theorem gaussian_contraction (t : Size I)
    (ha : ∀ u, len (A u).1 + s.cost (A u).2 ≤ t.cost u) (p : Bra I) :
    exterior s (gaussianMap A p) ≤ exterior t p := by
  apply le_cost
  intro x hx
  induction hx with
  | zero => rw [map_zero,exterior_zero]
  | add _ _ hp hq =>
    rw [map_add]
    exact (exterior_add _ _ _).trans (add_le_add hp hq)
  | scale z _ hp =>
    rw [map_smul,exterior_scale]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  | wedge g =>
    exact (wedge_cost e s A g).trans
      (Finset.prod_le_prod (fun _ _ => add_nonneg (len_nonneg _) (s.nonneg _)) fun _ _ => ha _)

end XuGap.Su2Construction.Joint
end
