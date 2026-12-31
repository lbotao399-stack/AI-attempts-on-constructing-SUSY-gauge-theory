import ChargeLimit.FreeGramMatched

/-! A finite list of ordinary two-point comparisons implies the scalar criterion. Zero coefficients are omitted. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

variable {r : ℕ → ℝ} {u : ℕ → ℂ} {ι : Type} {l : Filter ι}

def Active (α : Fin 4) (a b : Cube.Input) :=
  mirrorRow (unitSpin α) a * word (unitSpin α) b ≠ 0

def Reads (l : Filter ι) (α : Fin 4) (A : ι → Table) (B : Table) :=
  ∀ a b, Active α a b → Tendsto (fun i => A i a b) l (𝓝 (B a b))

lemma Reads.scalar {A : ι → Table} {B : Table} (h : Reads l α A B) :
    Tendsto (fun i => test (A i) (unitSpin α) (unitSpin α)) l
      (𝓝 (test B (unitSpin α) (unitSpin α))) := by
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  by_cases hn : Active α a b
  · exact (h a b hn).const_mul _
  rw [Active,not_ne_iff] at hn
  simp only [hn,zero_mul]
  exact tendsto_const_nhds

structure Entries (F : Flow) (D : Data) (g : Test) (α : Fin 4)
    (r : ℕ → ℝ) (u : ℕ → ℂ) (P : ℕ → ℕ → Table) : Prop where
  short : Tendsto r atTop (𝓝[>] 0)
  inner : ∀ n, ∀ᶠ i in atTop, Reads atTop α
    (fun j => F.measured (dilate (r n) g) (i,j)) (P n i)
  outer : ∀ n, Reads atTop α (P n) (observed D (dilate (r n) g))
  free : Reads atTop α (fun n => u n • observed D (dilate (r n) g)) (bare g)

theorem Entries.matched {P : ℕ → ℕ → Table} (h : Entries F D g α r u P)
    (hg : Free.Probe g) : Matched F D g α r u := by
  refine ⟨h.short,fun n => ?_,?_⟩
  · exact nested_of_limits _ ((h.inner n).mono fun i hi => hi.scalar) (h.outer n).scalar
  have ht := h.free.scalar
  simp_rw [test_scale,bare_test hg] at ht
  exact ht

end ChargeLimit.FreeGram
