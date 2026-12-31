import TargetReconstruction.FluxInputs.EndsEst

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

variable {Ω : T.domain} {X : ℕ → T.domain}

/-- The vectors whose pairing with the current tends to zero form a complex submodule. -/
def weak (T : Theory V) (X : ℕ → T.domain) : Submodule ℂ T.domain where
  carrier := {y | Tendsto (fun R => ⟪y,X R⟫_ℂ) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf] at *
    simpa only [inner_add_left,add_zero] using ha.add hb
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf] at *
    simpa only [inner_smul_left,mul_zero] using ha.const_mul (conj c)

/-- The parity rotation acts on a homogeneous word by the product of its signs. -/
theorem rotated (W : Wightman o T) (hΩ : (Ω : T.H) = T.vacuum)
    (v : Fin k → V) (f : Fin k → Test) (e : Fin k → ℂ)
    (he : ∀ i, o.par (v i) = e i • v i) :
    T.poincare 0 (-1) (T.word (List.ofFn fun i => (v i,f i)) Ω) =
      ↑((∏ i, e i) • T.word (List.ofFn fun i => (v i,f i)) Ω) := by
  induction k with
  | zero => simp [Theory.word,hΩ,W.vacuum_invariant]
  | succ k ih =>
    have a := ih (fun i => v i.succ) (fun i => f i.succ) (fun i => e i.succ) (fun i => he _)
    rw [List.ofFn_succ,Fin.prod_univ_succ]
    let x := T.word (List.ofFn fun i : Fin k => (v i.succ,f i.succ)) Ω
    change T.poincare 0 (-1) (T.field (v 0) (f 0) x) = ↑(_ • T.field (v 0) (f 0) x)
    rw [Ward.Orthogonal.turn_field W _ _ a,he,map_smul,
      show T.field (e 0 • v 0) (f 0) x = e 0 • T.field (v 0) (f 0) x from
        map_smul (W.labelMap (f 0) x) _ _,smul_comm,smul_smul]

omit [AddCommGroup V] [Module ℂ V] in
/-- A parity invariant vector is orthogonal to each member of an odd family. -/
theorem even_weak (hx : Estimate T X) (y : T.domain) (hy : T.poincare 0 (-1) y = y) :
    y ∈ weak T X := by
  change Tendsto (fun R => ⟪y,X R⟫_ℂ) atTop (𝓝 0)
  apply tendsto_const_nhds.congr
  intro R
  have a := (T.poincare 0 (-1)).inner_map_map (y:T.H) (X R : T.H)
  rw [hy,hx.odd,inner_neg_right] at a
  change 0 = ⟪(y:T.H),(X R:T.H)⟫_ℂ
  linear_combination a / 2

/-- A product of signs is a sign. -/
theorem signs (e : Fin k → ℂ) (he : ∀ i, e i = 1 ∨ e i = -1) :
    ∏ i, e i = 1 ∨ ∏ i, e i = -1 := by
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [← Finset.prod_pow]
  have a (i) : e i ^ 2 = 1 := by rcases he i with h|h <;> simp [h]
  simp [a]

/-- Membership in a submodule can be checked on homogeneous words. -/
theorem homogeneous (W : Wightman o T) (Ω : T.domain) (f : Fin k → Test)
    (P : Submodule ℂ T.domain)
    (hP : ∀ (v : Fin k → V) (e : Fin k → ℂ),
      (∀ i, (e i = 1 ∨ e i = -1) ∧ o.par (v i) = e i • v i) →
      T.word (List.ofFn fun i => (v i,f i)) Ω ∈ P) (v : Fin k → V) :
    T.word (List.ofFn fun i => (v i,f i)) Ω ∈ P := by
  induction k generalizing P with
  | zero => exact hP v 0 (fun i => Fin.elim0 i)
  | succ k ih =>
    let x := T.word (List.ofFn fun i : Fin k => (v i.succ,f i.succ)) Ω
    have aux (a : V) (z : ℂ) (hz : z = 1 ∨ z = -1) (ha : o.par a = z • a) :
        W.labelMap (f 0) x a ∈ P := by
      refine ih (fun i => f i.succ) (P.comap (T.field a (f 0))) ?_ (fun i => v i.succ)
      intro u e he
      have h := hP (Fin.cons a u) (Fin.cons z e) (by
        intro i
        cases i using Fin.cases with
        | zero => simpa using And.intro hz ha
        | succ j => simpa using he j)
      simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ] at h
      exact h
    have a := aux (v 0 + o.par (v 0)) 1 (Or.inl rfl) (by simp [Algebra.par_twice,add_comm])
    have b := aux (v 0 - o.par (v 0)) (-1) (Or.inr rfl) (by simp [Algebra.par_twice])
    have c := P.smul_mem (2 : ℂ)⁻¹ (P.add_mem a b)
    rw [map_add,map_sub,show ∀ a b : T.domain, a + b + (a - b) = a + a from fun a b => by abel,← two_smul ℂ,inv_smul_smul₀ (by norm_num)] at c
    rw [List.ofFn_succ]
    exact c

end
end TargetReconstruction.Flux.Ends
