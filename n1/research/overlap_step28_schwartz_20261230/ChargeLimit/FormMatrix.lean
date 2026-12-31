import ChargeLimit.FormLimit

/-! Move one closed charge across a pairing at a time.
In the mixed expression, only the right-hand argument
must be smooth. -/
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
namespace Gaps
variable {f g : Bool → Fin 2 → C.H}
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)

def mixedForm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f g : Bool → Fin 2 → E) (i j : Fin 2) :=
  ⟪f false i,g false j⟫_ℂ + ⟪f true j,g true i⟫_ℂ

def lowerForm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f g : Bool → Fin 2 → E) (μ : Fin 4) :=
  ∑ j, ∑ i, (sigma μ j i / 4) * mixedForm f g i j

include b p

theorem Expression.move (a : Expression q A B)
    (h : Linked C B u v) (k : Linked C A w z) : ⟪v,w⟫_ℂ = ⟪u,z⟫_ℂ := by
  obtain ⟨s,hs,ht⟩ := h.approximate
  exact tendsto_nhds_unique_of_eventuallyEq
    (ht.inner (𝕜 := ℂ) (tendsto_const_nhds (x := w)))
    (hs.inner (𝕜 := ℂ) (tendsto_const_nhds (x := z)))
    (Eventually.of_forall fun n => (a.linked_iff b p).mp k (s n))

lemma Joint.unique (h : Joint C q u f) (k : Joint C q u g) : f = g :=
  funext fun o => funext fun i =>
    (Expression.charge o i).linked_unique b p (h o i) (k o i)

lemma Joint.damped (h : Joint C q u f) (ht : 0 < t) :
    Joint C q (b.shifts.step C t 0 u) (fun o i => b.shifts.step C t 0 (f o i)) := by
  intro o i
  dsimp only
  rw [← b.damp_value p ht o i (h o i)]
  exact b.damp_graph p ht o i u

theorem Joint.inner (h : Joint C q u f) (v : C.smooth (q.lower 3))
    (k : Joint C q v g) (i j : Fin 2) :
    mixedForm f g i j = ⟪u,((b.Q p C true i * b.Q p C false j +
      b.Q p C false j * b.Q p C true i) v : C.H)⟫_ℂ := by
  have he : g = fun o i => (b.Q p C o i v:C.H) := k.unique b p
    (fun o i => (Expression.charge o i).value b p v)
  subst g
  rw [LinearMap.add_apply,Submodule.coe_add,inner_add_right,Module.End.mul_apply,
    Module.End.mul_apply]
  exact congrArg₂ (· + ·)
    ((Expression.charge true i).move b p (h false i)
      ((Expression.charge true i).value b p (b.Q p C false j v)))
    ((Expression.charge false j).move b p (h true j)
      ((Expression.charge false j).value b p (b.Q p C true i v)))

theorem Joint.left (h : Joint C q u f) (v : C.smooth (q.lower 3))
    (k : Joint C q v g) (μ : Fin 4) : lowerForm f g μ = ⟪u,(b.P p C μ v:C.H)⟫_ℂ := by
  rw [← b.inverse p C μ]
  simp only [lowerForm,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul,inner_sum,inner_smul_right,h.inner b p v k]

end Gaps
end ChargeLimit.Heat
