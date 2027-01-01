import Su2Construction.TestNorm

/-! Separation on the full exterior algebra. Bounds for arbitrary
algebraic duals here are finite-dimensional and used for separation only. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

section
variable {I : Type} [Fintype I] {k : ℕ}

theorem blade_basis (f : Fin k → Test I) :
    blade f = ∑ u : Fin k → I, (∏ j, f j (u j)) •
      blade (fun j => Pi.basisFun ℂ I (u j)) := by
  classical
  let e := Pi.basisFun ℂ I
  let A := (ExteriorAlgebra.ιMulti ℂ k (M := Test I)).toMultilinearMap
  have hs := A.map_sum (α := fun _ => I) (fun j i => f j i • e i)
  have h : (fun j => ∑ i, f j i • e i) = f := by
    funext j
    simpa only [e,Pi.basisFun_repr] using e.sum_repr (f j)
  rw [h] at hs
  refine hs.trans (Finset.sum_congr rfl fun u _ => ?_)
  exact A.map_smul_univ (fun j => f j (u j)) (fun j => e (u j))

theorem high_blade (hk : Fintype.card I < k) (f : Fin k → Test I) : blade f = 0 := by
  have he : (ExteriorAlgebra.ιMulti ℂ k (M := Test I)) = 0 := by
    refine Basis.ext_alternating (Pi.basisFun ℂ I) fun u hu => ?_
    have hc := Fintype.card_le_of_injective u hu
    rw [Fintype.card_fin] at hc
    exact (not_le.mpr hk hc).elim
  exact AlternatingMap.congr_fun he f

theorem dual_bound (φ : Ket I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (f : Fin d → Test I),
      ‖φ (blade f)‖ ≤ K * ∏ j, len (f j) := by
  classical
  let a := fun d => ∑ u : Fin d → I, ‖φ (blade (fun j => Pi.basisFun ℂ I (u j)))‖
  have ha : ∀ d, 0 ≤ a d := fun d => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let K := ∑ d ∈ Finset.range (Fintype.card I + 1), a d
  have hk : 0 ≤ K := Finset.sum_nonneg fun _ _ => ha _
  refine ⟨K,hk,fun d f => ?_⟩
  have h0 : 0 ≤ ∏ j, len (f j) := Finset.prod_nonneg fun _ _ => len_nonneg _
  by_cases ht : d ≤ Fintype.card I
  · have had : a d ≤ K := Finset.single_le_sum (fun i _ => ha i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right had h0)
    rw [blade_basis f,map_sum]
    unfold a
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [map_smul,norm_smul,norm_prod,mul_comm]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      fun j _ => PiLp.norm_apply_le ((EuclideanSpace.equiv I ℂ).symm (f j)) (u j)) (norm_nonneg _)
  · rw [high_blade (lt_of_not_ge ht),map_zero,norm_zero]
    exact mul_nonneg hk h0

end

theorem test_separates (h : finiteTest r μ P) (hp : 0 < μ) (ht : μ ≤ 1) :
    testNorm r μ P = 0 ↔ sameSource r P 0 := by
  refine ⟨fun he U hu => ?_,fun ha => (test_congr ha).trans (test_zero _ _)⟩
  change P U = 0
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ => ?_
  obtain ⟨K,hk,hd⟩ := dual_bound φ
  suffices hb : ‖φ (P U)‖ ≤ K * testNorm r μ P by
    rw [he,mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  refine le_test_mul h hk fun s hs => ?_
  clear h he
  induction hs with
  | zero => simp
  | agree h _ ih => rw [← h U hu]; exact ih
  | add _ _ ha hb =>
    rw [Pi.add_apply,map_add,mul_add]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  | word c f C L _ _ hC hL bc bf =>
    rw [insertion,map_smul,norm_smul,mul_left_comm K]
    refine mul_le_mul (bc U hu) ((hd _ _).trans ?_) (norm_nonneg _) hC
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => len_nonneg _) ?_) hk
    exact fun j _ => (bf U hu j).trans (le_mul_of_one_le_left (hL j)
      (Real.one_le_sqrt.mpr ((one_le_inv₀ hp).mpr ht)))

end XuGap.Su2Construction
end
