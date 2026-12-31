import ChargeLimit.FiniteExpansion
import ChargeLimit.AverageEquation
import ChargeLimit.AverageTrace

/-! Each test on one inserted word uses a row of its five-by-five
Gram matrix. The two-point cost is shared by all rows. Both are
obtained by finite expansions chosen independently of the fit. -/
noncomputable section
open Paper
namespace ChargeLimit.Ordered
open Physical Moment Monomials
variable {D : Data} {M : Functional}

lemma sampled_mem {F : PolynomialFamily} (hf : ∀ z y w t, F z y w t ∈ words 6) (j : Fin 5) :
    samples F j ∈ words 6 := by
  fin_cases j <;> apply hf

def clock : PolynomialFamily := fun z y w _ => total ![z,y,w]

lemma clock_mem (z y w t : ℂ) : clock z y w t ∈ words 6 :=
  words_mono (by decide : 2 ≤ 6) (total_mem _)

lemma clock_rule (M : Functional) : Rule .mixed fun z y w t => M (clock z y w t) := by
  obtain ⟨a,b,c,d,h⟩ := cell_quad M 0
  obtain ⟨e,f,g,i,k⟩ := cell_quad M 1
  have h₀ (z y w : ℂ) : M (cell z y 0) = Cells.quad a b c d ![z,y,w] := h ![z,y,w]
  have h₁ (z y w : ℂ) : M (cell z y 1) = Cells.quad e f g i ![z,y,w] := k ![z,y,w]
  refine (Rule.mixed (a+e) (b+f) (c+g) (d+i) 0).congr ?_
  intro z y w t
  change M (∑ α : Fin 2, cell z y α) = _
  rw [Fin.sum_univ_two,map_add,h₀ z y w,h₁ z y w]
  simp [Cells.quad]
  ring

def clockSample (D : Data) (j : Fin 5) : ℂ := observe D (sampled_mem clock_mem j)

def vacuumCost (D : Data) (x : Fit) : ℝ :=
  (combine .mixed (clockSample D) (x 0) (x 1) (x 2) 0).re

theorem vacuumCost_eq (h : Reads D 6 M) (x : Fit) : vacuumCost D x = Moment.cost M x := by
  have he : clockSample D = samples (fun z y w t => M (clock z y w t)) := by
    funext j
    rw [clockSample,h.observe,samples_apply M clock]
  rw [vacuumCost,he,(clock_rule M).interpolate]
  rfl

variable (B : TestFamily)

def gram (D : Data) (q : B.MomentEquation) (j : Fin 5) : ℂ :=
  observe D (sampled_mem (B.six q) j)

lemma gram_eq (h : Reads D 6 M) (q : B.MomentEquation) :
    gram B D q = samples (B.momentError M q) := by
  funext j
  rw [gram,h.observe]
  exact (samples_apply M (B.observable q) j).symm

def error (D : Data) (q : B.MomentEquation) (x : Fit) : ℂ :=
  combine (kind q.1.val.2.2) (gram B D q) (x 0) (x 1) (x 2) 1

theorem error_eq (h : Reads D 6 M) (q : B.MomentEquation) (x : Fit) :
    error B D q x = B.momentError M q (x 0) (x 1) (x 2) 1 := by
  rw [error,gram_eq B h]
  exact (operator_rule (M.comp (LinearMap.mulLeft ℂ (B.partner q)))
    q.1.val.1 q.1.val.2.1 q.1.val.2.2).interpolate _ _ _ _

end ChargeLimit.Ordered
