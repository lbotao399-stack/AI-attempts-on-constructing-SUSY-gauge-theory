import ChargeLimit.GapSystem

/-! A purely algebraic replacement for the derivative closure
hypothesis. Insert one formal spatial derivative on the right
and express this cut in the same fixed-arity family. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Gaps
open Complex Flux
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {t r : ℝ}
variable {q : Action D} {χ : Fin 3} {x y : D} {i : Fin 2} {L : Submodule ℂ D}
variable {F : Family} {m n k : ℕ} {j : Slot n} {u : Points n} {f : Points n → ℂ}
variable {W : Legs D}

def Insert (G : Entries D) (S : ℝ → Three → D → D) (q : Action D) (χ : Fin 3)
    (W : Legs D) (F : Family) :=
  ∀ n, ∀ f ∈ F n, ∀ (j : Slot n) (u : Points n),
    ∃ t, 0 < t ∧ ∃ o i, ∃ x ∈ W.short (first j), ∃ y ∈ W.short (last j),
      (u = 0 → x ∈ W.thin ∨ y ∈ W.thin) ∧ ∃ s : ℂ, s*s = 1 ∧
        (sectionAt j u f = fun r => s * defect G S q χ t o i x y r) ∧
        defect G S q χ t o i x (q.lower χ.castSucc y) ∈ Submodule.span ℂ (lines F j u)

def Commute (q : Action D) (χ : Fin 3) :=
  ∀ o i y, q.lower χ.castSucc (variation q o i y) = variation q o i (q.lower χ.castSucc y)

theorem Calculus.differentiate (b : Calculus G S q χ) (v : Commute q χ)
    (ht : 0 < t) (o : Bool) (i : Fin 2) (x y : D) (s : ℂ) :
    deriv (fun r => s * defect G S q χ t o i x y r) =
      (s*I) • defect G S q χ t o i x (q.lower χ.castSucc y) := by
  ext1 r
  have h := ((b.space χ t ht x (variation q o i y) r).sub
    (b.space χ t ht (variation q (!o) i x) y r)).const_mul s
  rw [v o i y,← mul_sub,← mul_assoc] at h
  exact h.deriv

namespace Insert
variable (h : Insert G S q χ W F)
include h

lemma cut : Cut G S q χ W F := by
  intro n f hf j u
  obtain ⟨t,ht,o,i,x,hx,y,hy,hu,s,hs,e,_⟩ := h n f hf j u
  exact ⟨t,ht,o,i,x,hx,y,hy,hu,s,hs,e⟩

lemma derivatives (b : Calculus G S q χ) (v : Commute q χ) : Derivatives F := by
  rintro n j u _ ⟨f,hf,rfl⟩
  obtain ⟨t,ht,o,i,x,_,y,_,_,s,_,e,p⟩ := h n f hf j u
  rw [e,b.differentiate v ht]
  exact Submodule.smul_mem _ _ p

theorem system (b : Calculus G S q χ) (v : Commute q χ)
    (g : W.Grading q χ) (a : Join G S q W F) : System G S q χ W F :=
  ⟨b,g,a,h.cut,h.derivatives b v⟩

end Insert
end ChargeLimit.Heat.Gaps
