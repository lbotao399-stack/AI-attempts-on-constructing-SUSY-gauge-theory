import ChargeLimit.FormDifferential
import ChargeLimit.FormInversion

/-! The full anticommutator forms on the joint domain.
No derivative of either vector is part of the mixed test. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v w z : C.H}
namespace Evolution
variable (V : Evolution C S) (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤)
variable {μ : Fin 4}
open Gaps
variable {f g : Bool → Fin 2 → C.H}
include V b p

def weakMomentum (μ : Fin 4) (u v : C.H) : ℂ :=
  -I * deriv (fun r => ⟪u,V.orbit μ v r⟫_ℂ) 0

theorem weak_entry (h : Joint C q u f) (k : Joint C q v g) (μ : Fin 4) :
    V.weakMomentum μ u v = lowerForm f g μ := by
  rw [weakMomentum,(V.form_derivative b p h k μ).deriv,← mul_assoc,
    neg_mul,I_mul_I,neg_neg,one_mul]

theorem form_mixed (h : Joint C q u f) (k : Joint C q v g) (i j : Fin 2) :
    ⟪f false i,g false j⟫_ℂ + ⟪f true j,g true i⟫_ℂ =
      2 * ∑ μ, sigma μ i j * V.weakMomentum μ u v := by
  simp only [V.weak_entry b p h k]
  exact mixed_recovery f g i j

omit V in
lemma pure_right (hn : NoChiralFlux G q) (h : Joint C q u f)
    (v : C.smooth (q.lower 3)) (hg : Joint C q v g) (o : Bool) (i j : Fin 2) :
    ⟪f (!o) i,g o j⟫_ℂ + ⟪f (!o) j,g o i⟫_ℂ = 0 := by
  have he : g = fun a l => (b.Q p C a l v:C.H) := hg.unique b p
    (fun a l => (Expression.charge a l).value b p v)
  subst g
  have eq (a l : Fin 2) : ⟪f (!o) a,(b.Q p C o l v:C.H)⟫_ℂ =
      ⟪u,((b.Q p C o a * b.Q p C o l) v:C.H)⟫_ℂ :=
    (Expression.charge o a).move b p (h (!o) a)
      ((Expression.charge o a).value b p (b.Q p C o l v))
  rw [eq,eq,← inner_add_right,← Submodule.coe_add,← LinearMap.add_apply,
    b.pure p C hn,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]

omit V in
theorem form_pure (hn : NoChiralFlux G q) (h : Joint C q u f) (k : Joint C q v g)
    (o : Bool) (i j : Fin 2) :
    ⟪f (!o) i,g o j⟫_ℂ + ⟪f (!o) j,g o i⟫_ℂ = 0 := by
  have ht (a l : Fin 2) := (tendsto_const_nhds (x := f (!o) a)).inner
    (𝕜 := ℂ) (b.shifts.recovery C (g o l))
  apply tendsto_nhds_unique_of_eventuallyEq ((ht i j).add (ht j i)) tendsto_const_nhds
  filter_upwards [eventually_mem_nhdsWithin] with t hp
  exact pure_right b p hn h ⟨_,heated_core b p hp v⟩ (k.damped b p hp) o i j

end Evolution
end ChargeLimit.Heat
