import VisibleFlow.Orbit

/-! Check covariance at the unprojected slots in the retained menu. Only phase-mismatched components of a bare evaluation can obstruct this test. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable (T : Tests X V)
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
variable (G : Module.End ℂ Y) (F : Y →ₗ[ℂ] Responses X) {d : ℕ}

theorem bare_pass (v : Y) :
    Pass T G F d v ↔
      ∀ a α l, retain true d (T.orders a) α l →
        T.sample a (F (G v) α) l = phase l * T.sample a (F v α) l := by
  rw [Pass,seen_iff]
  refine forall_congr' fun a => forall_congr' fun α =>
    forall_congr' fun l => forall_congr' fun _ => ?_
  change T.sample a (T.turn (F v α)) l = _ ↔ _
  rw [T.before,rho_at,eq_comm]

theorem pass_zero {v : Y} {z : ℂ} (p : G v = z • v) :
    Pass T G F d v ↔
      ∀ a α l, retain true d (T.orders a) α l →
        z ≠ phase l → T.sample a (F v α) l = 0 := by
  rw [bare_pass]
  simp only [p,map_smul,Pi.smul_apply,smul_eq_mul]
  refine forall_congr' fun a => forall_congr' fun α =>
    forall_congr' fun l => forall_congr' fun _ => ?_
  by_cases e : z = phase l
  · simp [e]
  · rw [← sub_eq_zero,← sub_mul,mul_eq_zero]
    simp [e,sub_ne_zero.mpr e]

theorem pass_span {S : Set Y} (h : Submodule.span ℂ S = ⊤)
    (p : ∀ x ∈ S, Pass T G F d x) : ∀ v, Pass T G F d v := by
  let A := (readings T.read true d).comp (T.act.comp F)
  let B := (readings T.read true d).comp (F.comp G)
  have k : Submodule.span ℂ S ≤ LinearMap.eqLocus A B :=
    Submodule.span_le.mpr (fun _ e => p _ e)
  rw [h] at k
  exact fun v => k (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ Y))

end VisibleFlow

#print axioms VisibleFlow.bare_pass
#print axioms VisibleFlow.pass_zero
#print axioms VisibleFlow.pass_span
