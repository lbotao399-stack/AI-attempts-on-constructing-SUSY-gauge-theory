import Su2Joint.Atomic

/-! The exterior norm is submultiplicative at every degree and detects every nonzero coefficient. No vacuum coefficient is singled out. -/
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

variable {I : Type} (s : Size I) (p q : Bra I)

theorem exterior_zero : exterior s 0 = 0 :=
  le_antisymm (Decomposition.bound .zero) (nonnegative _ _)

theorem exterior_one : exterior s 1 ≤ 1 := by
  simpa only [blade_nil,Finset.univ_eq_empty,Finset.prod_empty] using
    (Decomposition.wedge (s:=s) (fun _ : Fin 0 => (0 : Test I))).bound

theorem exterior_gen (u : Test I) : exterior s (gen u) ≤ s.cost u := by
  have h := (Decomposition.wedge (s:=s) (fun _ : Fin 1 => u)).bound
  rw [blade_head,blade_nil,mul_one,Fin.prod_univ_one] at h
  exact h

theorem exterior_add : exterior s (p+q) ≤ exterior s p + exterior s q := by
  refine sub_le_iff_le_add.mp (le_cost s p fun a ha => sub_le_iff_le_add.mpr ?_)
  exact sub_le_iff_le_add'.mp (le_cost s q fun b hb => sub_le_iff_le_add'.mpr (ha.add hb).bound)

theorem exterior_mul : exterior s (p*q) ≤ exterior s p * exterior s q := by
  refine le_multiple s q (nonnegative s p) fun y hy => ?_
  rw [mul_comm]
  exact le_multiple s p hy.nonneg fun x hx => by rw [mul_comm]; exact (hx.mul hy).bound

theorem exterior_scale_le (z : ℂ) : exterior s (z • p) ≤ ‖z‖ * exterior s p :=
  le_multiple _ _ (norm_nonneg _) fun _ h => (h.scale z).bound

theorem exterior_scale (z : ℂ) : exterior s (z • p) = ‖z‖ * exterior s p := by
  by_cases hz : z = 0
  · simp [hz,exterior_zero]
  have h := exterior_scale_le s (z • p) z⁻¹
  rw [inv_smul_smul₀ hz,norm_inv] at h
  exact le_antisymm (exterior_scale_le _ _ _) ((le_inv_mul_iff₀ (norm_pos_iff.mpr hz)).mp h)

theorem exterior_sum {J : Type} (S : Finset J) (f : J → Bra I) :
    exterior s (∑ i ∈ S, f i) ≤ ∑ i ∈ S, exterior s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [exterior_zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (exterior_add _ _ _).trans (add_le_add le_rfl ih)

theorem exterior_dual [Fintype I] (φ : Ket I) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q, ‖φ q‖ ≤ M * exterior s q := by
  classical
  obtain ⟨K,hK,h⟩ := s.control
  have hk : 0 ≤ K := zero_le_one.trans hK
  let a := fun d => ∑ u : Fin d → I, ‖φ (blade (fun j => Pi.basisFun ℂ I (u j)))‖
  have ha : ∀ d, 0 ≤ a d := fun d => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let M := ∑ d ∈ Finset.range (Fintype.card I + 1), a d * K^d
  have hn (i) : 0 ≤ a i * K^i := mul_nonneg (ha _) (pow_nonneg hk _)
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => hn _
  refine ⟨M,hm,fun q => le_multiple _ _ hm (fun x hx => ?_)⟩
  induction hx with
  | zero => simp
  | add _ _ b c => rw [map_add,mul_add]; exact (norm_add_le _ _).trans (add_le_add b c)
  | scale z _ b =>
    rw [map_smul,norm_smul,mul_left_comm M]
    exact mul_le_mul_of_nonneg_left b (norm_nonneg _)
  | @wedge k f =>
    by_cases ht : k ≤ Fintype.card I
    · have he : a k * K^k ≤ M := Finset.single_le_sum (fun i _ => hn i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      apply le_trans _ (mul_le_mul_of_nonneg_right he (Finset.prod_nonneg fun i _ => s.nonneg _))
      rw [blade_basis f,map_sum,mul_assoc]
      unfold a
      rw [Finset.sum_mul]
      apply (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      rw [map_smul,norm_smul,norm_prod,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have he := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => norm_nonneg _)
        (fun j _ => h (f j) (u j))
      simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using he
    rw [high_blade (lt_of_not_ge ht),map_zero,norm_zero]
    exact mul_nonneg hm (Finset.prod_nonneg fun _ _ => s.nonneg _)

theorem exterior_separates [Fintype I] : exterior s p = 0 ↔ p = 0 := by
  refine ⟨fun h => (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ => ?_,fun h => h ▸ exterior_zero _⟩
  obtain ⟨M,_,hm⟩ := exterior_dual s φ
  exact norm_eq_zero.mp (le_antisymm ((hm p).trans_eq (by rw [h,mul_zero])) (norm_nonneg _))

end XuGap.Su2Construction.Joint
end
