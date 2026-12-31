import ChargeLimit.GapJoin

/-! At each gap use the same two legs throughout that line.
Only the action on a single leg must be under control. -/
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

def variation (q : Action D) (o : Bool) := cond o q.left q.right

lemma Preserves.variation_mem (p : Preserves q χ L) (o : Bool) (i : Fin 2)
    (hx : x ∈ L) : variation q o i x ∈ L := by
  cases o
  · exact p.right i x hx
  · exact p.left i x hx

def defect (G : Entries D) (S : ℝ → Three → D → D) (q : Action D)
    (χ : Fin 3) (t : ℝ) (o : Bool) (i : Fin 2) (x y : D) (r : ℝ) :=
  orbitEntry G S t (spatialAxis χ) x (variation q o i y) r -
    orbitEntry G S t (spatialAxis χ) (variation q (!o) i x) y r

def Cut (G : Entries D) (S : ℝ → Three → D → D) (q : Action D) (χ : Fin 3)
    (W : Legs D) (F : Family) :=
  ∀ n, ∀ f ∈ F n, ∀ (j : Slot n) (u : Points n),
    ∃ t, 0 < t ∧ ∃ o i, ∃ x ∈ W.short (first j), ∃ y ∈ W.short (last j),
      (u = 0 → x ∈ W.thin ∨ y ∈ W.thin) ∧ ∃ s : ℂ, s*s = 1 ∧
        sectionAt j u f = fun r => s * defect G S q χ t o i x y r

namespace Calculus
variable (b : Calculus G S q χ)
include b

theorem one_leg (p : Preserves q χ L) (h : MatesOn G S q L)
    (ht : 0 < t) (o : Bool) (i : Fin 2) (hm : x ∈ L ∨ y ∈ L) (r : ℝ) :
    AnalyticAt ℝ (defect G S q χ t o i x y) r := by
  have a := b.positive p h
  rcases hm with hx | hy
  · exact (b.motion.left a hx ht _ r).fun_sub (b.motion.left a (p.variation_mem (!o) i hx) ht y r)
  · exact (b.motion.right a (p.variation_mem o i hy) ht x r).fun_sub (b.motion.right a hy ht _ r)

theorem lines_through (v : W.Grading q χ) (d : Join G S q W F) (c : Cut G S q χ W F)
    (p : Plane F) (h : Through F (2*m)) (n : ℕ) : LinesThrough F n m := by
  rintro j u hj _ ⟨f,hf,rfl⟩ r
  obtain ⟨t,ht,o,i,x,hx,y,hy,hu,s,_,he⟩ := c n f hf j u
  rw [he]
  apply (analyticAt_const (v := s)).fun_mul
  rcases hj with hs | hz
  · apply b.one_leg (v.levels m) (d.short b.shifts h) ht o i _ r
    exact hs.imp (fun e => W.monotone e hx) (fun e => W.monotone e hy)
  · exact b.one_leg v.plane (d.thin b.shifts p) ht o i (hu hz) r

end Calculus
end ChargeLimit.Heat.Gaps
