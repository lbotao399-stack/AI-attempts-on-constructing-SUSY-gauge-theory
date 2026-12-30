import SelectedSector.AlternatingPair

/-! Antisymmetrization has a two-word price, with the same exponent
and derivative slot. It acts only on a projected low label. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

variable {tr : Trajectory} {F : Fam} {n : ℕ}

def alternateFamily : Fam →ₗ[ℂ] Fam where
  toFun F i N := Finsupp.mapRange.linearMap alternate (F i N)
  map_add' F G := by funext i N; exact map_add (Finsupp.mapRange.linearMap alternate) (F i N) (G i N)
  map_smul' c F := by funext i N; exact map_smul (Finsupp.mapRange.linearMap alternate) c (F i N)

theorem alternateFamily_apply (F : Fam) (i N : ℕ) (γ : List (Fin 4)) :
    alternateFamily F i N γ = alternate (F i N γ) := rfl

theorem alternateFamily_refl (μ : Fin 4) (F : Fam) :
    alternateFamily (frefl μ F) = frefl μ (alternateFamily F) := by
  funext i N
  ext1 γ
  rw [alternateFamily_apply,frefl_apply,frefl_apply,alternateFamily_apply,
    map_smul,alternate_refl]

theorem alternateFamily_par (F : Fam) :
    alternateFamily (fpar F) = fpar (alternateFamily F) := by
  funext i N
  ext1 γ
  rw [alternateFamily_apply,fpar_apply,fpar_apply,alternateFamily_apply,alternate_par]

theorem alternate_degree {P : Raw} (ha : P ∈ polyDim 6) (hb : P ∈ polyDim n) :
    alternate P ∈ polyDim n := by
  rcases le_or_gt 6 n with hn|hn
  · exact LatticeDag.OneMap.polyDim_mono hn (alternate_six ha).1
  · rw [MassLift.low_zero (by omega : n ≤ 5) hb,map_zero]
    exact zero_mem _

theorem alternate_cost (h : Good tr n F) (h₆ : Good tr 6 F) :
    Good tr n (alternateFamily F) := by
  refine ⟨fun i N γ => alternate_degree
    (LatticeDag.OneMap.polyDim_mono (Nat.sub_le 6 _) (h₆.1 i N γ)) (h.1 i N γ),?_⟩
  intro γ l ε hε
  obtain ⟨C,hC⟩ := h.2 γ l ε hε
  obtain ⟨D,hD⟩ := h.2 γ l.reverse ε hε
  refine ⟨‖(1/2:ℂ)‖ * (C + D),fun i N => ?_⟩
  have e := hD i N
  rw [wordWeight_reverse] at e
  rw [alternateFamily_apply,alternate_apply,coeff_smul,norm_mul,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖coeffL l (F i N γ - reverseRaw (F i N γ))‖ ≤ _
  rw [map_sub]
  refine (norm_sub_le _ _).trans (add_le_add (hC i N) ?_)
  change ‖coeff l (reverseRaw _)‖ ≤ _
  rwa [reverseRaw_coeff]

#print axioms XuGap.SelectedSector.alternateFamily
#print axioms XuGap.SelectedSector.alternateFamily_apply
#print axioms XuGap.SelectedSector.alternateFamily_refl
#print axioms XuGap.SelectedSector.alternateFamily_par
#print axioms XuGap.SelectedSector.alternate_degree
#print axioms XuGap.SelectedSector.alternate_cost
end XuGap.SelectedSector
