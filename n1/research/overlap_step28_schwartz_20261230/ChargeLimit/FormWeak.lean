import ChargeLimit.FormBounds

/-! A bounded subsequence of scalar heat costs gives
all four maximal domains. Riesz representation is used
only on the already constructed Gram space. -/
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

lemma component_le {E : Type} [NormedAddCommGroup E] (v : Bool → Fin 2 → E)
    (o : Bool) (i : Fin 2) : ‖v o i‖ ^ 2 ≤ quadratic v := by
  unfold quadratic
  apply le_trans _ (Finset.single_le_sum
    (f := fun j => ‖v false j‖ ^ 2 + ‖v true j‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i))
  cases o
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

namespace Gaps

def FiniteCost (w : ShiftLaw G S) (C : Carrier G) (u : C.H) : Prop :=
  ∃ M : ℝ, ∃ᶠ t in 𝓝[>] (0:ℝ), heatCost w C u t ≤ t * M

def Joint (C : Carrier G) (q : Action D) (u : C.H) (v : Bool → Fin 2 → C.H) : Prop :=
  ∀ o i, Linked C (variation q o i) u (v o i)

namespace Calculus
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
include b p

theorem weak_bound {M : ℝ} (h : ∃ᶠ t in 𝓝[>] (0:ℝ), heatCost b.shifts C u t ≤ t*M)
    (o : Bool) (i : Fin 2) (x : D) :
    ‖⟪u,C.eval (variation q (!o) i x)⟫_ℂ‖ ≤ Real.sqrt M * ‖C.eval x‖ := by
  have ht := ((b.shifts.recovery C u).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := C.eval (variation q (!o) i x)))).norm
  by_contra! hn
  obtain ⟨t,hc,ht',he⟩ := (h.and_eventually
    (eventually_mem_nhdsWithin.and (ht.eventually (lt_mem_nhds hn)))).exists
  have hp : 0 < t := ht'
  have hx := (component_le (fun o i => b.damp p C hp o i u) o i).trans
    ((mul_le_mul_iff_right₀ hp).mp ((b.lower p hp u).trans hc))
  have hg := ((Expression.charge o i).linked_iff b p).mp (b.damp_graph p hp o i u) x
  apply not_le_of_gt he
  change ‖⟪b.shifts.step C t 0 u,C.eval (variation q (!o) i x)⟫_ℂ‖ ≤ _
  rw [← inner_conj_symm,hg,norm_conj,mul_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hx) (norm_nonneg _))

theorem joint_of_cost (h : FiniteCost b.shifts C u) : ∃ v, Joint C q u v := by
  obtain ⟨M,hm⟩ := h
  let f := fun o i => (innerSL ℂ u).toLinearMap.comp (C.eval.comp (variation q (!o) i))
  choose v hv using fun o i => C.words.represent (f o i) (b.weak_bound p hm o i)
  refine ⟨v,fun o i => ((Expression.charge o i).linked_iff b p).mpr fun x => ?_⟩
  rw [← inner_conj_symm (C.eval x),hv]
  exact (inner_conj_symm _ _).symm

end Calculus
end Gaps
end ChargeLimit.Heat
