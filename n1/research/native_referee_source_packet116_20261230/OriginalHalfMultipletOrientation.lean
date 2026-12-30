import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace OriginalQuarter
open scoped BigOperators
/-- Exact Gaussian-integer tm in original time-first (4,1,2,3) order. -/
def tmG (μ : Fin 4) (i j : Fin 2) : GaussianInt :=
  if i=j then
    if μ=0 then 1 else if μ=3 then if i=0 then ⟨0,-1⟩ else ⟨0,1⟩ else 0
  else if μ=1 then ⟨0,-1⟩ else if μ=2 then if i=0 then -1 else 1 else 0

/-- Original orientation ε1234=+1. Time first changes the sign to −1. -/
def lcG (a b c d : Fin 4) : GaussianInt :=
  if a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d then 0 else
    if ((if a>b then 1 else 0)+(if a>c then 1 else 0)+(if a>d then 1 else 0)+
        (if b>c then 1 else 0)+(if b>d then 1 else 0)+(if c>d then 1 else 0):ℕ)%2=0
      then -1 else 1

def formG (a b μ ν : Fin 4) : GaussianInt :=
  (if μ=a ∧ ν=b then 1 else 0) - (if μ=b ∧ ν=a then 1 else 0)

/-- Twice the antisymmetrization on undotted slots of the vector pair.
On two-forms the leftover dotted pair is symmetric. -/
def projG (F : Fin 4→Fin 4→GaussianInt) (a b d e : Fin 2) : GaussianInt :=
  ∑ μ : Fin 4,∑ ν : Fin 4,F μ ν *
    (tmG μ b d * tmG ν a e - tmG μ a d * tmG ν b e)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The actual undotted-alternating projection sees the + Hodge component
in these literal tm and lc conventions. Test all oriented two-form basis
elements and all four spin indices by exact integer arithmetic. -/
theorem half_orientation_all (a b : Fin 4) (h : a≠b) (α β d e : Fin 2) :
    projG (fun μ ν=>lcG μ ν a b) α β d e =
      projG (formG a b) α β d e := by
  have H : ∀(a b : Fin 4), a≠b→∀(α β d e : Fin 2),
    projG (fun μ ν=>lcG μ ν a b) α β d e =
      projG (formG a b) α β d e := by decide
  exact H a b h α β d e

set_option maxRecDepth 100000 in
/-- Explicit nonzero test: F01=1, (*F)23=−1, undotted indices
(α,β)=(1,0), equal dotted 0. Both projections are −2i. -/
theorem half_orientation_witness :
    projG (formG 0 1) 1 0 0 0=⟨0,-2⟩ ∧
    projG (fun μ ν=>lcG μ ν 0 1) 1 0 0 0=⟨0,-2⟩ ∧
    (⟨0,-2⟩:GaussianInt)≠0 := by decide

#print axioms half_orientation_all
#print axioms half_orientation_witness
end OriginalQuarter
