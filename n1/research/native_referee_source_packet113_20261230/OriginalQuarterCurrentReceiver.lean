import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Complex.Basic
namespace OriginalQuarter
open scoped BigOperators
noncomputable section
variable {L V : Type*} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup V] [Module ℂ V]

abbrev Current (W : Type*) := Fin 4 → Fin 2 → W
abbrev Tensors := Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
abbrev Spin := Matrix (Fin 2) (Fin 2) ℂ

/-- Exact component form of the original `QuarterCurrent` in GoT's frame.
A,B are the actual INVERSE Weyl matrices (κ.1⁻¹,κ.2⁻¹). -/
def upperRow (t : Tensors) (q : L→ₗ[ℂ] L) (J : Current L)
    (γ b b' : Fin 2) : L := ∑ μ,t μ b b' • q (J μ γ)

def lowerRow (t : Tensors) (A B : Spin) (J : Current L)
    (γ b b' : Fin 2) : L :=
  ∑ c,∑ c',∑ γ',(A b c * B b' c' * A γ γ') • ∑ μ,t μ c c' • J μ γ'

def Covariant (t : Tensors) (q : L→ₗ[ℂ] L) (A B : Spin) (J : Current L) : Prop :=
  ∀ γ b b', upperRow t q J γ b b'=lowerRow t A B J γ b b'

/-- Exact coefficient inverse of the actual low odd 24-coordinate map. If
its actual current row transforms and the map intertwines the lattice
quarter action, the label array transforms EXACTLY (not modulo null). -/
theorem quarterCurrent_of_coeffInverse (t : Tensors) (qL : L→ₗ[ℂ] L)
    (qV : V→ₗ[ℂ] V) (A B : Spin) (R : L≃ₗ[ℂ] V) (J : Current V)
    (hR : ∀ x,R (qL x)=qV (R x)) (hJ : Covariant t qV A B J) :
    Covariant t qL A B (fun μ γ=>R.symm (J μ γ)) := by
  intro γ b b'
  apply R.injective
  simpa only [upperRow,lowerRow,map_sum,map_smul,hR,LinearEquiv.apply_symm_apply] using hJ γ b b'

/-- If a current name array and its lattice quarter image lie in the same
odd weight-seven subspace and the actual physical source read has ZERO
kernel there (original free rank 24 plus actual lattice field equations),
its covariance modulo null is exact. No theory rotation or full_turn
hypothesis occurs. -/
theorem quarterCurrent_of_oddInjection (t : Tensors) (qL : L→ₗ[ℂ] L)
    (qV : V→ₗ[ℂ] V) (A B : Spin) (R : L→ₗ[ℂ] V)
    (W : Submodule ℂ L) (J : Current L)
    (hJ : ∀ μ γ,J μ γ∈W) (hq : ∀ x∈W,qL x∈W)
    (hinj : ∀ x∈W,R x=0→x=0)
    (hR : ∀ x∈W,R (qL x)=qV (R x))
    (hphys : Covariant t qV A B (fun μ γ=>R (J μ γ))) :
    Covariant t qL A B J := by
  intro γ b b'
  have h1 : upperRow t qL J γ b b'∈W := by
    unfold upperRow
    exact Submodule.sum_mem W fun μ hμ=>W.smul_mem _ (hq _ (hJ μ γ))
  have h2 : lowerRow t A B J γ b b'∈W := by
    unfold lowerRow
    exact Submodule.sum_mem W fun c hc=>Submodule.sum_mem W fun c' hc'=>
      Submodule.sum_mem W fun γ' hγ'=>W.smul_mem _ (Submodule.sum_mem W fun μ hμ=>W.smul_mem _ (hJ μ γ'))
  have hz : R (upperRow t qL J γ b b'-lowerRow t A B J γ b b')=0 := by
    rw [map_sub,sub_eq_zero]
    unfold upperRow lowerRow
    simp only [map_sum,map_smul,hR _ (hJ _ _)]
    exact hphys γ b b'
  exact sub_eq_zero.mp (hinj _ (W.sub_mem h1 h2) hz)

#print axioms quarterCurrent_of_coeffInverse
#print axioms quarterCurrent_of_oddInjection
end
end OriginalQuarter
