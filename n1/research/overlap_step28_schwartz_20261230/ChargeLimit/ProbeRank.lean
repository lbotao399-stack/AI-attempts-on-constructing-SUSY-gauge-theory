import ChargeLimit.Six
import ChargeLimit.Residual
import ChargeLimit.Rigidity

/-! After the Wightman data are fixed, at most six *individual
scalar equations* suffice to determine all Ward equations. The
selection works simultaneously at every right-side normalization. -/
noncomputable section
open Paper
namespace ChargeLimit.Physical
open Monomials
variable {T : QuantumTheory} (u v : T.domain) (n : ℕ) (l : Paper.Field) (f : Test)

lemma pair_row (J L K M : ℕ → Op T) (d : ℂ) :
    Row fun z y _ t =>
      element (doubleAt (z • J + y • L) (star z • K + star y • M) n l f) u v - t*d := by
  simp only [element_eq,doubleAt]
  exact mixed_action J L K M _ _ _ _ _ d

lemma pure_row (J L K M : ℕ → Op T) :
    Row fun z y _ _ =>
      element (doubleAt (z • J + y • L) (z • K + y • M) n l f) u v := by
  simp only [element_eq,doubleAt]
  exact same_action J L K M _ _ _ _ _

theorem residual_row (s : Slot) : Row fun z y w t => residual u v n f z y w t s := by
  let F := matrixElement u v
  cases s with
  | div α =>
    refine (first (F (divCurrent T 1 0 α f)) (F (divCurrent T 0 1 α f)) 0).congr ?_
    intro z y w t
    simp only [residual,element_eq,split_div T z y,map_add,map_smul,smul_eq_mul,mul_zero,sub_zero]
    rfl
  | single α b =>
    refine (first (F (singleAt T 1 0 α n b f)) (F (singleAt T 0 1 α n b f))
      (variation T 1 α b f u v)).congr ?_
    intro z y w t
    simp only [residual,element_eq,split_single T z y,map_add,map_smul,smul_eq_mul,variation_scale T w]
    rfl
  | mixed α β l =>
    refine (pair_row u v n l f (leftTest T 1 0 α) (leftTest T 0 1 α)
      (rightTest T 1 0 β) (rightTest T 0 1 β)
      (drift (mixedWeight α β) (T.field l f) (dagger T l f) u v)).congr ?_
    intro z y w t
    rw [residual,split_left T z y α,split_right T z y β]
  | pure α β l =>
    refine (pure_row u v n l f (leftTest T 1 0 α) (leftTest T 0 1 α)
      (leftTest T 1 0 β) (leftTest T 0 1 β)).congr ?_
    intro z y w t
    rw [residual,split_left T z y α,split_left T z y β]

namespace TestFamily
variable (B : TestFamily) (V : Kinematics T)

theorem error_row (q : B.Equation) : Row (B.errorAt V q) := residual_row _ _ _ _ _

def Determines (s : Finset B.Equation) : Prop :=
  ∀ z y w t, (∀ q ∈ s, B.errorAt V q z y w t = 0) ↔ ∀ q, B.errorAt V q z y w t = 0

theorem determining_scalar : ∃ s : Finset B.Equation, s.card ≤ 6 ∧ B.Determines V s :=
  six (B.error_row V)

theorem determining :
    ∃ s : Finset B.Probe, s.card ≤ 6 ∧
      ∀ z y w, (∀ p ∈ s, B.Pass V z y w p) ↔ ∀ p, B.Pass V z y w p := by
  classical
  obtain ⟨s,hc,he⟩ := B.determining_scalar V
  refine ⟨s.image Prod.fst,Finset.card_image_le.trans hc,fun z y w => ⟨?_,fun h p _ => h p⟩⟩
  intro h
  apply (B.physical_equations V z y w).mp
  apply (he z y w 1).mp
  intro q hq
  have hf := B.equations V q.1 z y w 1
  rw [one_smul] at hf
  exact hf.mpr (h _ (Finset.mem_image_of_mem _ hq)) q.2

end TestFamily
end ChargeLimit.Physical
