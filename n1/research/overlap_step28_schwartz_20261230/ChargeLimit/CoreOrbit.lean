import ChargeLimit.CoreAlgebra

/-! The group preserves the maximal domains of all four
generators, as well as their common smooth domain. -/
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
include V b p

theorem linked_generator (μ : Fin 4) (u v : C.H) :
    Linked C (q.lower μ) u v ↔ HasDerivAt (V.orbit μ u) (I • v) 0 := by
  rw [← V.generator b p,← (((Gaps.Expression.lower b.built μ).paired b p).closable
    b.shifts C).graph_closure_eq_closure_graph]
  rfl

theorem orbit_derivative (h : Linked C (q.lower μ) u v) (r : ℝ) :
    HasDerivAt (V.orbit μ u) (I • V.orbit μ v r) r := by
  have hs := ((V.linked_generator b p μ u v).mp h).scomp_of_eq r
    ((hasDerivAt_id' r).sub_const r) (sub_self r).symm
  rw [one_smul] at hs
  have hd := ((V.full.rep.op (r • basis μ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hs
  change HasDerivAt _ (V.full.edge (r • basis μ) (I • v)) _ at hd
  rw [V.full.scale] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards with s
  change V.full.edge (s • basis μ) u =
    V.full.edge (r • basis μ) (V.full.edge ((s-r) • basis μ) u)
  rw [← V.full.add,← add_smul,add_sub_cancel]

theorem translates (h : Linked C (q.lower μ) u v) (x : X) :
    Linked C (q.lower μ) (V.full.edge x u) (V.full.edge x v) := by
  rw [V.linked_generator b p]
  have hd := ((V.full.rep.op x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((V.linked_generator b p μ u v).mp h)
  change HasDerivAt _ (V.full.edge x (I • v)) _ at hd
  rw [V.full.scale] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards with s
  change V.full.edge (s • basis μ) (V.full.edge x u) =
    V.full.edge x (V.full.edge (s • basis μ) u)
  rw [← V.full.add,← V.full.add,add_comm]

theorem preserves (hu : u ∈ C.smooth (q.lower 3)) (x : X) :
    V.full.edge x u ∈ C.smooth (q.lower 3) := by
  obtain ⟨f,rfl,hf⟩ := hu
  exact ⟨fun n => V.full.edge x (f n),rfl,fun n => V.translates b p (hf n) x⟩

theorem momentum (μ : Fin 4) (u : C.smooth (q.lower 3)) :
    (b.P p C μ u : C.H) = -I • deriv (V.orbit μ u) 0 := by
  have h := (V.linked_generator b p μ u _).mp ((Gaps.Expression.lower b.built μ).value b p u)
  rw [h.deriv,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul]
  rfl

end Evolution
end ChargeLimit.Heat
