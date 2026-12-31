import LatticeSymm.Generators
import LatticeDag.Split.Charges.List

/-! The colour contraction is taken in the original order, curvature
followed by the gluino, before passing to the smooth-field quotient. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm

def rawPair (a b i : Fin 4) : Raw :=
  ∑ c : Fin 3, FreeAlgebra.ι ℂ ((.curv [] a b, c) : Factor) *
    FreeAlgebra.ι ℂ ((.gluino [] i, c) : Factor)

theorem rawPair_dim (a b i : Fin 4) : rawPair a b i ∈ polyDim 7 := by
  refine ⟨sum_mem fun c _ => Submodule.subset_span ?_, fun u => NameList.turn_pair u _ _⟩
  exact ⟨[(.curv [] a b, c), (.gluino [] i, c)], by simp, by simp [wordWeight, Letter.weight],
    by simp [word]⟩

def pair (a b i : Fin 4) : Label :=
  ⟨classicalZero.mkQ (rawPair a b i), Submodule.mem_iSup_of_mem 7 ⟨_, rawPair_dim a b i, rfl⟩⟩

theorem pair_dim (a b i : Fin 4) : pair a b i ∈ Label.dim 7 := ⟨_, rawPair_dim a b i, rfl⟩

theorem rawPair_turn (ρ σ a b i : Fin 4) :
    quarter ρ σ (rawPair a b i) =
    ((dirSign σ a : ℂ) * dirSign σ b) • ∑ j, spinT ρ σ i j •
      rawPair (Equiv.swap ρ σ a) (Equiv.swap ρ σ b) j := by
  have nil : sign σ [] = 1 := by simp [sign]
  simp only [rawPair, map_sum, map_mul, quarter_ι, qFactor, sign_cons, nil, mul_one, one_mul,
    one_smul, List.map_nil, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem pair_turn (ρ σ a b i : Fin 4) :
    lquarter ρ σ (pair a b i) =
    ((dirSign σ a : ℂ) * dirSign σ b) • ∑ j, spinT ρ σ i j •
      pair (Equiv.swap ρ σ a) (Equiv.swap ρ σ b) j := by
  apply Subtype.ext
  rw [lquarter_mk ρ σ _ (rawPair a b i) rfl, rawPair_turn]
  change _ = labels.subtype (((dirSign σ a : ℂ) * dirSign σ b) • ∑ j, spinT ρ σ i j •
    pair (Equiv.swap ρ σ a) (Equiv.swap ρ σ b) j)
  simp only [map_sum, map_smul]
  rfl

theorem pair_value (Φ : Smooth) (a b i : Fin 4) :
    Φ.eval (pair a b i).1 =
    ExteriorAlgebra.ι ℂ (fun k => ∑ c, Φ.curvature a b 0 c * Φ.ψ k i 0 c) := by
  change Φ.value (rawPair a b i) = _
  have h (x : Factor) : Φ.value (FreeAlgebra.ι ℂ x) = Φ.factor x := FreeAlgebra.lift_ι_apply _ _
  rw [rawPair, map_sum]
  simp only [map_mul, h, Smooth.factor, Smooth.covs, List.foldr_nil, ← Algebra.smul_def, ← map_smul,
    ← map_sum]
  congr 1


end LatticeSymm

#print axioms LatticeSymm.rawPair_dim
#print axioms LatticeSymm.pair_dim
#print axioms LatticeSymm.rawPair_turn
#print axioms LatticeSymm.pair_turn
#print axioms LatticeSymm.pair_value
