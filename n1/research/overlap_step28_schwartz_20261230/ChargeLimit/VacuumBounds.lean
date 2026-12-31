import ChargeLimit.ProjectionCost
import ChargeLimit.BlockErgodic

/-! A bound on one adjoint row at a time, with no dimension hypothesis.
The quotient in the left hand side is essential: the local field
polynomials themselves need not be bounded on the Hilbert space. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered

def back : Word → End
  | [] => 1
  | (l,f)::w => back w * reverseField l f

def VacuumBounds (m : Word → ℂ) : Prop :=
  ∀ w : Word, ∃ C : ℝ, 0 ≤ C ∧
    ∀ v : Formal, fixedSquare m (back w v) ≤ C^2 * square m v

namespace Realization
variable {T : QuantumTheory} (V : Kinematics T)

lemma back_eval (w : Word) (v : Formal) :
    domainEval V (back w v) = reverseProduct T w (domainEval V v) := by
  induction w generalizing v with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    simp only [back,reverseProduct,Module.End.mul_apply,ih,reverseField,dagger,
      LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,prepend_eval]

end Realization
end ChargeLimit.GNS

namespace ChargeLimit.Vacua
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} (W : SectorBase T)

theorem all_costs (v : Formal) :
    IsGLB (costs (vacuumNumber (kinBase W)) v) (‖project W (evaluation (kinBase W) v)‖^2) := by
  let V := kinBase W
  let x := evaluation V v
  constructor
  · rintro _ ⟨d,hd,rfl⟩
    rw [square_eval W,map_sub]
    have hb := pow_le_pow_left₀ (norm_nonneg _) ((translations W).P_bound
      (evaluation (kinBase W) (v-d))) 2
    rw [← show project W = (translations W).P from rfl,map_sub,map_sub,
      differences_zero W hd.2,sub_zero] at hb
    exact hb
  intro C hC
  obtain ⟨d,hd,ht⟩ := project_differences W x
  have he := ((tendsto_const_nhds (x:=x)).sub ht).norm.pow 2
  rw [sub_sub_cancel] at he
  apply ge_of_tendsto he
  refine Eventually.of_forall fun n => ?_
  obtain ⟨e,he',hs⟩ := approximate_difference W (hd n)
  refine ge_of_tendsto (((tendsto_const_nhds (x:=x)).sub hs).norm.pow 2)
    (Eventually.of_forall fun i => ?_)
  exact hC ⟨_,he' i,by rw [square_eval W,map_sub]⟩

lemma all_projections (v : Formal) : fixedSquare (vacuumNumber (kinBase W)) v =
    ‖project W (evaluation (kinBase W) v)‖^2 :=
  (all_costs W v).csInf_eq ⟨_,0,Submodule.zero_mem _,rfl⟩

def BoundedRows : Prop :=
  ∀ w : Word, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : T.domain,
    ‖project W (reverseProduct T w p)‖ ≤ C * ‖(p:T.H)‖

theorem rows_iff (h : WordCore W) :
    VacuumBounds (vacuumNumber (kinBase W)) ↔ BoundedRows W := by
  have he (w : Word) (C : ℝ) (hc : 0 ≤ C) (v : Formal) :
      fixedSquare (vacuumNumber (kinBase W)) (back w v) ≤
        C^2 * square (vacuumNumber (kinBase W)) v ↔
      ‖project W (reverseProduct T w (domainEval (kinBase W) v))‖ ≤
        C * ‖(domainEval (kinBase W) v:T.H)‖ := by
    rw [all_projections W,square_eval W,← mul_pow,
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)),
      ← back_eval,domainEval_val,domainEval_val]
  constructor
  · intro hb w
    obtain ⟨C,hc,hu⟩ := hb w
    refine ⟨_,hc,fun p => ?_⟩
    obtain ⟨v,rfl⟩ := domain_onto W h p
    exact (he w C hc v).mp (hu v)
  intro hb w
  obtain ⟨C,hc,hu⟩ := hb w
  exact ⟨_,hc,fun v => (he w C hc v).mpr (hu _)⟩

end ChargeLimit.Vacua
