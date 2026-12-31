import ChargeLimit.CoreJacobi
import ChargeLimit.CoreNull

/-! Time commutation from the shifted pairing forces
commutation with all the other momentum operators too.
The homogeneous brackets enter only here. -/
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
namespace Gaps.Calculus
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤) (C : Carrier G)
variable (h : NoChiralFlux G q)

theorem trace_P :
    bracketOf (b.Q p C true) (b.Q p C false) 0 0 +
      bracketOf (b.Q p C true) (b.Q p C false) 1 1 = (4:ℂ) • b.P p C 3 := by
  simp only [bracketOf,b.mixed,← Finset.sum_add_distrib,← add_smul,trace_weights,
    ite_smul,zero_smul]
  simp

lemma trace_commute (o : Bool) (i : Fin 2) :
    Commute (b.Q p C o i) (bracketOf (b.Q p C o) (b.Q p C (!o)) 0 0 +
      bracketOf (b.Q p C o) (b.Q p C (!o)) 1 1) := by
  have he := (b.time_commute p C o i).smul_right (4:ℂ)
  rw [← b.trace_P p C] at he
  cases o
  · simp only [bracketOf,Bool.not_false]
    rw [add_comm (_ * _),add_comm (b.Q p C false 1 * _)]
    exact he
  · exact he

include h

theorem bracket_commute (o : Bool) (i j k : Fin 2) :
    Commute (b.Q p C o i) (b.Q p C true j * b.Q p C false k +
      b.Q p C false k * b.Q p C true j) := by
  have he := jacobi_two _ _ (b.pure p C h o) (b.trace_commute p C o) i
  cases o
  · rw [add_comm]
    exact he k j
  · exact he j k

theorem central (o : Bool) (i : Fin 2) (μ : Fin 4) :
    Commute (b.Q p C o i) (b.P p C μ) := by
  rw [← b.inverse p C μ]
  exact Commute.sum_right _ _ _ fun j _ => Commute.sum_right _ _ _ fun k _ =>
    (b.bracket_commute p C h o i k j).smul_right _

theorem polynomial_central (a : Expression q A B) (μ : Fin 4) :
    Commute (a.act b p C) (b.P p C μ) := by
  induction a with
  | one => rw [Expression.act_one]; exact Commute.one_left _
  | charge o i => exact b.central p C h o i μ
  | add a c ha hc => rw [a.act_add b p c]; exact ha.add_left hc
  | smul z a ha => rw [a.act_smul b p z]; exact ha.smul_left z
  | mul a c ha hc => rw [a.act_mul b p c]; exact ha.mul_left hc

end Gaps.Calculus
end ChargeLimit.Heat
