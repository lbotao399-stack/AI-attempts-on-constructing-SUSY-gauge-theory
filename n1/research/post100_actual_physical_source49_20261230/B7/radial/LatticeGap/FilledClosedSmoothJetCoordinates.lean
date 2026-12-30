import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
/-! Actual chosen closed smooth curvature-jet coordinates. This is a
coordinate extension on a smooth Bianchi jet, NEVER a finite clover
identity or a change to the actual selected coefficient table. -/
noncomputable section
open scoped BigOperators Matrix
namespace LatticeGap.FilledClosedSmoothJetCoordinates
-- Literal definition in FilledWeightSevenHalvesDictionary and
-- FilledWeightNineHalvesMixed, copied to avoid the heavy exterior import.
abbrev Plane := {p : Fin 4 × Fin 4 // p.1 < p.2}
abbrev Full := Fin 4 × Plane
abbrev Closed := {p : Fin 4 × Plane // ¬ p.1 < p.2.val.1}

def full (μ ρ σ : Fin 4) (h : ρ < σ) : Full := (μ,⟨(ρ,σ),h⟩)

def restrict (q : Full → ℂ) : Closed → ℂ := fun p => q p.1

def complete (q : Closed → ℂ) (p : Full) : ℂ :=
  if h : p.1 < p.2.val.1 then
    q ⟨full p.2.val.1 p.1 p.2.val.2 (lt_trans h p.2.property), by
      simp [full]; omega⟩ -
    q ⟨full p.2.val.2 p.1 p.2.val.1 h, by
      simp [full]; have hp := p.2.property; omega⟩
  else q ⟨p,h⟩

theorem restrict_complete (q : Closed → ℂ) : restrict (complete q) = q := by
  funext p
  simp [restrict,complete,p.property]

theorem complete_kept (q : Closed → ℂ) (p : Full) (h : ¬ p.1 < p.2.val.1) :
    complete q p = q ⟨p,h⟩ := by
  simp [complete,h]

theorem complete_bianchi (q : Closed → ℂ) (μ ρ σ : Fin 4) (h1 : μ < ρ) (h2 : ρ < σ) :
    complete q (full μ ρ σ h2) -
      complete q (full ρ μ σ (lt_trans h1 h2)) +
      complete q (full σ μ ρ h1) = 0 := by
  have h3 : ¬ρ < μ := not_lt_of_ge (le_of_lt h1)
  have h4 : ¬σ < μ := not_lt_of_ge (le_of_lt (lt_trans h1 h2))
  simp [complete,full,h1,h3,h4]

def IsClosed (q : Full → ℂ) : Prop :=
  ∀ μ ρ σ (h1 : μ < ρ) (h2 : ρ < σ),
    q (full μ ρ σ h2) - q (full ρ μ σ (lt_trans h1 h2)) +
      q (full σ μ ρ h1) = 0

theorem complete_isClosed (q : Closed → ℂ) : IsClosed (complete q) :=
  complete_bianchi q

theorem complete_restrict (q : Full → ℂ) (hq : IsClosed q) :
    complete (restrict q) = q := by
  funext p
  by_cases h : p.1 < p.2.val.1
  · have hh := hq p.1 p.2.val.1 p.2.val.2 h p.2.property
    simp only [complete,dif_pos h,restrict]
    have hp : full p.1 p.2.val.1 p.2.val.2 p.2.property = p := by
      cases p with
      | mk a b =>
        cases b with
        | mk c h => cases c; rfl
    rw [hp] at hh
    linear_combination -hh
  · simp [complete,restrict,h]

/-- Canonical support-one representative of the independent coordinate
functional. The physical selected J may be another fixed representative. -/
def selector : Matrix Closed Full ℂ := fun c p => if p=c.1 then 1 else 0

theorem selector_read (q : Full → ℂ) (c : Closed) :
    (selector *ᵥ q) c = restrict q c := by
  classical
  simp [Matrix.mulVec,dotProduct,selector,restrict,ite_mul]

theorem selector_row_norm (c : Closed) :
    ∑ p : Full, Complex.normSq (selector c p) = 1 := by
  classical
  simp [selector,apply_ite]

#print axioms restrict_complete
#print axioms complete_kept
#print axioms complete_bianchi
#print axioms complete_isClosed
#print axioms complete_restrict
#print axioms selector_read
#print axioms selector_row_norm
end LatticeGap.FilledClosedSmoothJetCoordinates
end
