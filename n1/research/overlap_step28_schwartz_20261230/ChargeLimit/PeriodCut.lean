import ChargeLimit.PeriodJoin

/-! At the cut use the same two legs while moving the gap.
The extra identity for a derivative insertion is a finite sum.
Each of its coefficients has a limit independent of the gap. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open scoped InnerProductSpace
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {M : ℕ → Entries D} {r : ℕ → D} {i : ℕ → ℕ}
variable {S : ℝ → Three → D → D} {q : Flux.Action D} {χ : Fin 3}
open Gaps
variable {α : ℕ → Type} {n : ℕ} {F : ℕ → Table α} {f : Table α} {W : Legs D}

def Combination (F : ℕ → Table α) (χ : Fin 3) (j : Slot n) (u : Points n)
    (d : ℕ → ℝ → ℂ) : Prop :=
  ∃ m, ∃ a : Fin m → Row α n, ∃ c : ℕ → Fin m → ℂ,
    (∀ l, CauchySeq (fun k => c k l)) ∧ ∀ s : ℝ, Tendsto (fun k =>
      d k s - ∑ l, c k l * sectionAt j u ((a l).eval (F k) χ) s) atTop (𝓝 0)

def CutTest (M : ℕ → Entries D) (S : ℝ → Three → D → D)
    (q : Flux.Action D) (χ : Fin 3) (W : Legs D) (F : ℕ → Table α) :=
  ∀ n (a : Row α n) (j : Slot n) (u : Points n),
    ∃ t, 0 < t ∧ ∃ o i, ∃ x ∈ W.short (first j), ∃ y ∈ W.short (last j),
      (u = 0 → x ∈ W.thin ∨ y ∈ W.thin) ∧ ∃ s : ℂ, s*s = 1 ∧
        (∀ r, Tendsto (fun k => sectionAt j u (a.eval (F k) χ) r -
          s * defect (M k) S q χ t o i x y r) atTop (𝓝 0)) ∧
        Combination F χ j u (fun k => defect (M k) S q χ t o i x (q.lower χ.castSucc y))

theorem ReadsTable.combination (h : ReadsTable F f) {j : Slot n} {u : Points n}
    {d : ℕ → ℝ → ℂ} {g : ℝ → ℂ} (hc : Combination F χ j u d)
    (hd : ∀ r, Tendsto (fun k => d k r) atTop (𝓝 (g r))) :
    g ∈ Submodule.span ℂ (lines (family (collected f) χ) j u) := by
  obtain ⟨m,a,c,ht,he⟩ := hc
  choose z hz using fun l => cauchySeq_tendsto_of_complete (ht l)
  have eq : g = ∑ l, z l • sectionAt j u ((a l).eval f χ) := by
    ext1 r
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sectionAt]
    exact (match_iff (hd r) (tendsto_finsetSum _ fun l _ =>
      (hz l).mul ((a l).limit h χ (Function.update u j r)))).mp (he r)
  rw [eq]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
    (Submodule.subset_span ((a l).line f χ j u))

namespace ReadsGram
variable (a : ReadsGram M G)
include a

lemma line_limit (S : ℝ → Three → D → D) (q : Flux.Action D) (χ : Fin 3) (t : ℝ)
    (o : Bool) (i : Fin 2) (x y : D) (s : ℝ) :
    Tendsto (fun k => defect (M k) S q χ t o i x y s) atTop (𝓝 (defect G S q χ t o i x y s)) :=
  (a _ _).sub (a _ _)

theorem insert (b : ReadsTable F f) (h : CutTest M S q χ W F) :
    Insert G S q χ W (family (collected f) χ) := by
  rintro n _ ⟨_,⟨v,rfl⟩,X,hX,rfl⟩ j u
  let w : Row α n := ⟨v,X,hX⟩
  obtain ⟨t,ht,o,i,x,hx,y,hy,hu,s,hs,he,hc⟩ := h n w j u
  refine ⟨t,ht,o,i,x,hx,y,hy,hu,s,hs,?_,b.combination hc (a.line_limit _ _ _ _ _ _ _ _)⟩
  ext1 r
  exact (match_iff (w.limit b χ (Function.update u j r))
    ((a.line_limit S q χ t o i x y r).const_mul s)).mp (he r)

end ReadsGram
end ChargeLimit.Heat.Period
