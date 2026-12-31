import ChargeLimit.WardCarrier

/-! Split a cut word at an arbitrary slot, varying both the
field label and the derivative direction at that slot. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
variable {A : ℕ → Coefficients}
open GNS
open Physical (Word vec product product_append)
variable {l : Fin k → Paper.Field} {u : Fin k → Test} {q : 𝓢(Points k,ℂ)}

lemma split_letter {E : Type} (v : Fin k → E) (j : Fin k) :
    ∃ a b : List E, ∀ x : E, List.ofFn (Function.update v j x) = a ++ x::b := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    cases j using Fin.cases with
    | zero =>
      refine ⟨[],List.ofFn (fun i => v i.succ),fun x => ?_⟩
      simp [List.ofFn_succ]
    | succ j =>
      obtain ⟨a,b,he⟩ := ih (fun i => v i.succ) j
      refine ⟨v 0::a,b,fun x => ?_⟩
      have hi (i : Fin k) : Function.update v j.succ x i.succ =
          Function.update (fun r => v r.succ) j x i := by
        by_cases h : i = j
        · subst i
          simp
        simp [Function.update_of_ne,h]
      simp only [List.ofFn_succ,Function.update_of_ne (Fin.succ_ne_zero j).symm,hi,he,
        List.cons_append]

def variedTests (u : Fin k → Test) (j : Fin k) (μ : Fin 4) :=
  Function.update u j (partialTest (u j) μ)

lemma varied_compact (hu : ∀ i, HasCompactSupport (⇑(u i))) (j : Fin k) (μ : Fin 4) :
    ∀ i, HasCompactSupport (⇑(variedTests u j μ i)) := by
  intro i
  by_cases he : i = j
  · subst i
    rw [variedTests,Function.update_self]
    exact partial_compact (hu j) μ
  rw [variedTests,Function.update_of_ne he]
  exact hu i

lemma varied_gradient (hu : ∀ i, HasCompactSupport (⇑(u i))) (j : Fin k) (μ : Fin 4) :
    diff (axis j μ) (packetTest u) = packetTest (variedTests u j μ) := by
  let v : Input k := ⟨fun _ => .bilinear true,u,hu⟩
  exact SchwartzMap.ext (gradient v j μ)

lemma split_cut (l : Fin k → Paper.Field) (hu : ∀ i, HasCompactSupport (⇑(u i)))
    (j : Fin k) (n : ℕ) :
    ∃ p r : Word, ∀ (μ : Fin 4) (b : Paper.Field),
      cutWord (Function.update l j b) (varied_compact hu j μ) n =
        p ++ (b,waveTest n (partial_compact (hu j) μ))::r := by
  obtain ⟨p,r,he⟩ := split_letter (fun i => (l i,waveTest n (hu i))) j
  refine ⟨p,r,fun μ b => ?_⟩
  rw [← he,cutWord,tuple]
  apply congrArg List.ofFn
  funext i
  have hw {f g : Test} (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
      (h : f = g) : waveTest n hf = waveTest n hg := by
    subst g
    rfl
  by_cases hij : i = j
  · subst i
    rw [Function.update_self,Function.update_self]
    exact Prod.ext rfl (hw _ _ (Function.update_self ..))
  rw [Function.update_of_ne hij,Function.update_of_ne hij]
  exact Prod.ext rfl (hw _ _ (Function.update_of_ne hij ..))

end ChargeLimit.LatticeWard
