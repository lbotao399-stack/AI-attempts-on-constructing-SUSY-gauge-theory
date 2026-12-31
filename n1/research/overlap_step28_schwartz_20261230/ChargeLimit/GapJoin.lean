import ChargeLimit.GapLegs

/-! Joining the reflected and unreflected legs at positive
distance gives one ordinary graded Ward reading. The signs
appear before proving any of the readings zero. -/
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

def Match (G : Entries D) (S : ℝ → Three → D → D) (q : Action D)
    (t : ℝ) (i : Fin 2) (x y : D) (z : ℂ) :=
  ∃ s : ℂ, s*s = 1 ∧ z = s * (G x (S t 0 (q.left i y)) - G (q.right i x) (S t 0 y))

lemma Match.cancel {z : ℂ} (h : Match G S q t i x y z) (e : z = 0) :
    G x (S t 0 (q.left i y)) = G (q.right i x) (S t 0 y) := by
  obtain ⟨s,hs,hz⟩ := h
  have he := congrArg (s * ·) (hz.symm.trans e)
  rw [← mul_assoc,hs,one_mul,mul_zero] at he
  exact sub_eq_zero.mp he

structure Join (G : Entries D) (S : ℝ → Three → D → D) (q : Action D)
    (W : Legs D) (F : Family) : Prop where
  length : ∀ t, 0 < t → ∀ i n m, ∀ x ∈ W.length n, ∀ y ∈ W.length m,
    ∃ f ∈ F (n+m), ∃ u, Match G S q t i x y (f u)
  plane : ∀ t, 0 < t → ∀ i, ∀ x ∈ W.plane, ∀ y ∈ W.plane,
    ∃ n, ∃ f ∈ F n, Match G S q t i x y (f 0)

namespace Join
variable (jv : Join G S q W F) (w : ShiftLaw G S)
include jv w

theorem thin (h : Plane F) : MatesOn G S q W.thin := by
  apply mates_span w
  intro t ht i x hx y hy
  obtain ⟨n,f,hf,he⟩ := jv.plane t ht i x hx y hy
  exact he.cancel (h n f hf)

theorem short (h : Through F (2*m)) : MatesOn G S q (W.short m) := by
  apply mates_span w
  rintro t ht i x ⟨k,hk,hx⟩ y ⟨n,hn,hy⟩
  obtain ⟨f,hf,u,he⟩ := jv.length t ht i k n x hx y hy
  exact he.cancel (h (k+n) (by omega) u f hf)

theorem all (v : W.Grading q χ) (h : Vanishes F) : MatesOn G S q ⊤ := by
  rw [← v.span]
  apply mates_span w
  intro t ht i x hx y hy
  obtain ⟨k,hx⟩ := mem_iUnion.mp hx
  obtain ⟨n,hy⟩ := mem_iUnion.mp hy
  obtain ⟨f,hf,u,he⟩ := jv.length t ht i k n x hx y hy
  exact he.cancel (h (k+n) u f hf)

end Join
end ChargeLimit.Heat.Gaps
