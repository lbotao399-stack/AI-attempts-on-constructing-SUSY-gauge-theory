import OrderedIndex.Coefficients

/-! Conjugation and arithmetic means stay inside the original class of renormalization maps. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.Symmetry LatticeCharacter
namespace OrderedIndex

variable {tr : Trajectory}

def conjugate (R : Renormalization tr) : Renormalization tr where
  ren i N := (Finsupp.mapRange.linearMap rawQuarter.toLinearMap).comp
    ((R.ren i N).comp (lQuarter.comp (lQuarter.comp lQuarter)))
  ren_dim i N n V h γ := rawQuarter_dim (R.ren_dim i N n _
    (lQuarter_dim n _ (lQuarter_dim n _ (lQuarter_dim n V h))) γ)
  ren_bound n V h γ l ε he := by
    obtain ⟨C,hC⟩ := R.ren_bound n _
      (lQuarter_dim n _ (lQuarter_dim n _ (lQuarter_dim n V h))) γ l ε he
    refine ⟨C,fun i N => ?_⟩
    exact (norm_coeff_quarter l _).le.trans (hC i N)

theorem conjugate_ren (R : Renormalization tr) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (conjugate R).ren i N V γ = rawQuarter (R.ren i N (lQuarter (lQuarter (lQuarter V))) γ) :=
  rfl

def midpoint (R S : Renormalization tr) : Renormalization tr where
  ren i N := (2:ℂ)⁻¹ • (R.ren i N + S.ren i N)
  ren_dim i N n V h γ :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ (R.ren_dim i N n V h γ) (S.ren_dim i N n V h γ))
  ren_bound n V h γ l ε he := by
    obtain ⟨C,hC⟩ := R.ren_bound n V h γ l ε he
    obtain ⟨D,hD⟩ := S.ren_bound n V h γ l ε he
    refine ⟨(C+D)/2,fun i N => ?_⟩
    let P := R.ren i N V γ
    let Q := S.ren i N V γ
    change ‖coeffL l ((2:ℂ)⁻¹ • (P + Q))‖ ≤ _
    rw [map_smul, map_add, norm_smul, norm_inv, Complex.norm_ofNat]
    have a := add_le_add (hC i N) (hD i N)
    have b := (norm_add_le (coeffL l P) (coeffL l Q)).trans a
    linarith

theorem midpoint_ren (R S : Renormalization tr) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (midpoint R S).ren i N V γ = (2:ℂ)⁻¹ • (R.ren i N V γ + S.ren i N V γ) :=
  rfl

end OrderedIndex

#print axioms OrderedIndex.conjugate_ren
#print axioms OrderedIndex.midpoint_ren
