import ChargeLimit.OperatorBoundary
import ChargeLimit.OperatorRate

/-! The closed graph of the lowered insertion is exactly
the strong derivative graph of the reconstructed group, with
the convention of the article. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}
variable {C : Carrier G} {μ : Fin 4}
namespace Evolution
variable (V : Evolution C S) (b : Gaps.Calculus G S q χ)

def orbit (μ : Fin 4) (u : C.H) (r : ℝ) := V.full.edge (r • basis μ) u

include b

theorem word_derivative (μ : Fin 4) (x : D) :
    HasDerivAt (V.orbit μ (C.eval x)) (I • C.eval (q.lower μ x)) 0 :=
  V.full.strong (fun _ ht => V.rate b ht x μ)

lemma weak {u v : C.H} (hp : HasDerivAt (V.orbit μ u) (I • v) 0) (x : D) :
    ⟪C.eval (q.lower μ x),u⟫_ℂ = ⟪C.eval x,v⟫_ℂ := by
  have he := (V.word_derivative b μ x).inner ℂ hp
  have ht : (fun r => ⟪V.orbit μ (C.eval x) r,V.orbit μ u r⟫_ℂ) =
      fun _ => ⟪C.eval x,u⟫_ℂ := funext fun r =>
    (V.full.unitary (r • basis μ)).inner_map_map _ _
  rw [ht] at he
  have hz := he.unique (hasDerivAt_const (0:ℝ) ⟪C.eval x,u⟫_ℂ)
  simp only [orbit,zero_smul,V.full.zero,inner_smul_left,inner_smul_right,conj_I] at hz
  apply mul_left_cancel₀ I_ne_zero
  linear_combination -hz

variable (h : Gaps.MatesOn G S q ⊤)
include h

theorem generator (μ : Fin 4) (u v : C.H) :
    (u,v) ∈ (C.op (q.lower μ)).closure.graph ↔ HasDerivAt (V.orbit μ u) (I • v) 0 := by
  have a := Gaps.Expression.lower b.built μ
  have p := a.paired b h
  rw [← (p.closable b.shifts C).graph_closure_eq_closure_graph]
  exact ⟨fun hp => V.full.strong (fun _ ht => V.rate_closure b hp ht),
    fun hp => p.graph b.shifts C (a.regular b h) (V.weak b hp)⟩

theorem domain (μ : Fin 4) (u : C.H) :
    u ∈ (C.op (q.lower μ)).closure.domain ↔ DifferentiableAt ℝ (V.orbit μ u) 0 := by
  constructor
  · intro hu
    exact ((V.generator b h μ u _).mp
      ((C.op (q.lower μ)).closure.mem_graph ⟨u,hu⟩)).differentiableAt
  intro hd
  let v := -I • deriv (V.orbit μ u) 0
  have hv : HasDerivAt (V.orbit μ u) (I • v) 0 := by
    rw [show I • v = deriv (V.orbit μ u) 0 by
      unfold v; rw [smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]]
    exact hd.hasDerivAt
  obtain ⟨z,hz⟩ := (C.op (q.lower μ)).closure.mem_graph_iff'.mp ((V.generator b h μ u v).mpr hv)
  exact (show (z:C.H) = u from congrArg Prod.fst hz) ▸ z.property

theorem generator_value (μ : Fin 4) (u : (C.op (q.lower μ)).closure.domain) :
    (C.op (q.lower μ)).closure u = -I • deriv (V.orbit μ u) 0 := by
  have hd := (V.generator b h μ u _).mp ((C.op (q.lower μ)).closure.mem_graph u)
  rw [hd.deriv,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul]

end Evolution
end ChargeLimit.Heat
