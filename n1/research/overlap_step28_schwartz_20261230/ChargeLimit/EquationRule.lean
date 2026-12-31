import ChargeLimit.EquationIBP
import ChargeLimit.WardBalance

/-! Auxiliary responses at the original signed integral. Retain integrability
on both sides through finite linear combinations. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

open LatticeWard (Readable pair expect_scale expect_sum expect_sub readable readable_sum)
variable {β : ℝ} {c : SU2 → ℝ} {O A B R S : Mark N}

structure Rule (β : ℝ) (c : SU2 → ℝ) (O A R : Mark N) : Prop where
  lhs : Readable β c A
  rhs : Readable β c (fun U => O U * R U)
  eq : expectation β c A = pair β c O R

lemma Rule.scale (h : Rule β c O A R) (z : ℂ) :
    Rule β c O (fun U => z • A U) (fun U => z • R U) := by
  have k : (fun U => O U * (z • R U)) = (fun U => z • (O U * R U)) :=
    funext fun U => mul_smul_comm _ _ _
  refine ⟨h.lhs.scale z,by rw [k]; exact h.rhs.scale z,?_⟩
  rw [expect_scale,h.eq,pair,pair,k,expect_scale]

lemma Rule.sub (h : Rule β c O A R) (k : Rule β c O B S) :
    Rule β c O (fun U => A U - B U) (fun U => R U - S U) := by
  have l : (fun U => O U * (R U - S U)) = (fun U => O U * R U - O U * S U) :=
    funext fun U => mul_sub _ _ _
  refine ⟨h.lhs.sub k.lhs,by rw [l]; exact h.rhs.sub k.rhs,?_⟩
  rw [expect_sub h.lhs k.lhs,h.eq,k.eq,pair,pair,pair,l,expect_sub h.rhs k.rhs]

lemma Rule.add (h : Rule β c O A R) (k : Rule β c O B S) :
    Rule β c O (fun U => A U + B U) (fun U => R U + S U) := by
  simpa only [neg_smul,one_smul,sub_neg_eq_add] using h.sub (k.scale (-1))

lemma Rule.sum {ι : Type} [Fintype ι] {A R : ι → Mark N}
    (h : ∀ j, Rule β c O (A j) (R j)) :
    Rule β c O (fun U => ∑ j, A j U) (fun U => ∑ j, R j U) := by
  have k : (fun U => O U * ∑ j, R j U) = (fun U => ∑ j, O U * R j U) :=
    funext fun U => Finset.mul_sum _ _ _
  have i (j) := (h j).rhs
  refine ⟨readable_sum fun j => (h j).lhs,by rw [k]; exact readable_sum i,?_⟩
  rw [expect_sum (fun j => (h j).lhs),pair,k,expect_sum i]
  exact Finset.sum_congr rfl fun j _ => (h j).eq

theorem Rule.erase (h : Rule β c O A R) (k : ∀ U, A U = 0) :
    pair β c O R = 0 := by
  rw [← h.eq,show A = (fun _ => 0) from funext k,LatticeWard.expect_zero]

theorem gauge_rule (r : Bool) (β : ℝ) (hc : IsCutoff c) (h : Smooth O)
    (e : Edge N) (a : Fin 3) :
    Rule β c O (markDiff r e a O)
      (fun U => -force r (opposite N) (wilsonFamily N β hc) e a U) := by
  obtain ⟨hi,hj,k⟩ := links (w:=wilsonFamily N β hc) r (opposite N) e a (wilson_smooth β hc) h
  exact ⟨hi,hj,congrArg (· / latticeIntegral (N:=N) β c (fun _ => 1)) k⟩

end ChargeLimit.Equation
