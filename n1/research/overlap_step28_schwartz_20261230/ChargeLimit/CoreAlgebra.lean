import ChargeLimit.CoreClosed

/-! The mixed anticommutator as a literal equation of
endomorphisms. Momentum preserves the common smooth domain. -/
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
namespace Gaps.Expression
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
variable (a : Expression q A B) (c : Expression q T U)

lemma act_sum {ι : Type} (s : Finset ι) (f g : ι → Module.End ℂ D)
    (h : ∀ j, Expression q (f j) (g j)) (C : Carrier G) :
    (sum s f g h).act b p C = ∑ j ∈ s, (h j).act b p C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ((sum ∅ f g h).act_congr b p zero (by simp) C).trans
      (by simp [act_zero])
  | @insert i s hi ih =>
    have he := (sum (insert i s) f g h).act_congr b p
      ((h i).add (sum s f g h)) (Finset.sum_insert hi) C
    rw [he,(h i).act_add b p (sum s f g h),ih,Finset.sum_insert hi]

theorem commute_time (C : Carrier G) :
    Commute (a.act b p C) ((lower b.built 3).act b p C) := by
  let e := lower b.built 3
  ext1 x
  have hg := b.commute_linked p a (e.value b p x) (a.value b p x)
    (a.value b p (e.act b p C x))
  exact Subtype.ext (e.linked_unique b p hg (e.value b p (a.act b p C x)))

end Gaps.Expression
namespace Gaps.Calculus
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤) (C : Carrier G)

def Q (o : Bool) (i : Fin 2) := (Expression.charge o i).act b p C
def P (μ : Fin 4) := (Expression.lower b.built μ).act b p C

theorem mixed (i j : Fin 2) :
    b.Q p C true i * b.Q p C false j + b.Q p C false j * b.Q p C true i =
      ∑ μ, mixedWeight i j μ • b.P p C μ := by
  let a := Expression.charge (q := q) true i
  let c := Expression.charge (q := q) false j
  let e := fun μ => (Expression.lower b.built μ).smul (mixedWeight i j μ)
  have he := ((a.mul c).add (c.mul a)).act_congr b p (Expression.sum Finset.univ _ _ e)
    (show q.anti i j = q.translation i j from LinearMap.ext fun x => (b.built x).close i j) C
  rw [(a.mul c).act_add b p (c.mul a),a.act_mul b p c,c.act_mul b p a,
    Expression.act_sum b p _ _ _ e] at he
  have hr (μ : Fin 4) : (e μ).act b p C = mixedWeight i j μ • b.P p C μ :=
    (Expression.lower b.built μ).act_smul b p _ C
  simp only [hr] at he
  exact he

theorem inverse (μ : Fin 4) :
    (∑ j, ∑ i, (sigma μ j i / 4) •
      (b.Q p C true i * b.Q p C false j + b.Q p C false j * b.Q p C true i)) = b.P p C μ := by
  simp only [mixed,Finset.smul_sum,smul_smul]
  conv_lhs =>
    enter [2,j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,inverse_weight]
  simp

theorem time_commute (o : Bool) (i : Fin 2) : Commute (b.Q p C o i) (b.P p C 3) :=
  (Expression.charge o i).commute_time b p C

end Gaps.Calculus
end ChargeLimit.Heat
