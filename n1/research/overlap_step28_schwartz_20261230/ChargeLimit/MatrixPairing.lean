import ChargeLimit.CompactPairing
import ChargeLimit.MatrixContinuity

/-! Every mixed vacuum matrix element satisfies the scalar Majorana
recursion on full Schwartz words. This is a statement about sesquilinear
forms with two independent invariant arguments. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical

def Separate (m : Word → ℂ) : Prop :=
  ∀ (a b : Word) (l : Paper.Field), Continuous fun f => m (a ++ (l,f)::b)

variable {m : Word → ℂ}

lemma Separate.right (h : Separate m) (u a b : Word) (l : Paper.Field) :
    Continuous fun f => entry m u (a ++ (l,f)::b) := by
  induction u generalizing a with
  | nil => exact h a b l
  | cons e u ih =>
    rcases e with ⟨j,g⟩
    simp only [entry]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (ih ((i,mirror g)::a))

lemma Separate.left (h : Separate m) (v a b : Word) (l : Paper.Field) :
    Continuous fun f => entry m (a ++ (l,f)::b) v := by
  induction a generalizing v with
  | nil =>
    simp only [List.nil_append,entry]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      ((h.right b [] v i).comp continuous_mirror)
  | cons e a ih =>
    rcases e with ⟨j,g⟩
    simp only [List.cons_append,entry]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (ih ((i,mirror g)::v))

end ChargeLimit.GNS

namespace ChargeLimit.Vacua.Family
open Physical Ordered GNS
variable {T : QuantumTheory} {W : SectorBase T} (F : Family W)

lemma separate (x y : Fixed W) : Separate (F.reading x y) :=
  fun a b l => continuous_const.inner ((F.continuous_matrix a b l).clm_apply continuous_const)

theorem pairing (x y : Fixed W) (u v : Word) :
    entry (F.reading x y) u v = ⟪F.apply u x,F.apply v y⟫_ℂ := by
  obtain ⟨B⟩ := test_family_exists
  refine B.extend_word (fun w => entry (F.reading x y) w v = ⟪F.apply w x,F.apply v y⟫_ℂ)
    (fun a b l => isClosed_eq ((F.separate x y).left v a b l)
      (((F.continuous_apply a b l).clm_apply continuous_const).inner continuous_const)) ?_ u
  intro c
  exact B.extend_word
    (fun w => entry (F.reading x y) (B.decode c) w = ⟪F.apply (B.decode c) x,F.apply w y⟫_ℂ)
    (fun a b l => isClosed_eq ((F.separate x y).right _ a b l)
      (continuous_const.inner ((F.continuous_apply a b l).clm_apply continuous_const)))
    (fun d => F.compact_pairing (B.compact c) (B.compact d) x y) v

theorem gram_eq (x y : Fixed W) (u v : Formal) :
    gram (entry (F.reading x y)) u v = ⟪F.lift u x,F.lift v y⟫_ℂ := by
  simp only [lift,Finsupp.linearCombination_apply,Finsupp.sum,gram,sum_apply,smul_apply]
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,← F.pairing,starRingEnd_apply,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_left_comm _ _ _).symm

end ChargeLimit.Vacua.Family
