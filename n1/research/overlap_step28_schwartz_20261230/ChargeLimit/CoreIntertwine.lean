import ChargeLimit.CoreTrajectory

/-! A bounded map respecting a single closed generator
graph commutes with every real translation on that axis. -/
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

theorem bounded_axis (μ : Fin 4) (L : C.H →L[ℂ] C.H)
    (h : ∀ u v, Linked C (q.lower μ) u v → Linked C (q.lower μ) (L u) (L v))
    (r : ℝ) (u : C.H) : L (V.orbit μ u r) = V.orbit μ (L u) r := by
  let R := V.full.rep.op (r • basis μ)
  refine C.words.total.induction_on (p := fun z => L (R z) = R (L z)) u
    (isClosed_eq (L.continuous.comp R.continuous) (R.continuous.comp L.continuous)) ?_
  intro x
  have hw := (Gaps.Expression.lower b.built μ).linked_word b p C x
  have he := V.trajectory b p μ (fun s => L (V.orbit μ (C.eval x) s))
    (fun s => L (V.orbit μ (C.eval (q.lower μ x)) s)) (fun s => by
      have hd := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (V.orbit_derivative b p hw s)
      rw [← map_smul]
      exact hd) (fun s => h _ _ (V.translates b p hw _)) r
  rw [show V.orbit μ (C.eval x) 0 = C.eval x by simp [orbit,V.full.zero]] at he
  exact he

omit V b p in
lemma all_axes {pred : X → Prop} (hz : pred 0)
    (ha : ∀ x y, pred x → pred y → pred (x+y))
    (he : ∀ (μ : Fin 4) (r : ℝ), pred (r • basis μ)) (x : X) : pred x := by
  have hs (s : Finset (Fin 4)) : pred (∑ i ∈ s, x i • basis i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact ha _ _ (he _ _) ih
  have hx : x = ∑ i, x i • basis i := by
    ext j
    simp [basis,Pi.single_apply]
  exact hx.symm ▸ hs Finset.univ

end Evolution
end ChargeLimit.Heat
