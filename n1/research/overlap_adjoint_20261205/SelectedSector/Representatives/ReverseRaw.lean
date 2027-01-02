import LatticeDag.OneMap

/-! Linear reversal. No conjugation or graded sign is built into this map. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

open MulOpposite

def reverseRaw : Raw →ₗ[ℂ] Raw :=
  (opLinearEquiv ℂ (M := Raw)).symm.toLinearMap ∘ₗ
    (FreeAlgebra.lift ℂ (fun p : Factor => op (FreeAlgebra.ι ℂ p))).toLinearMap

theorem reverseRaw_generator (p : Factor) :
    reverseRaw (FreeAlgebra.ι ℂ p) = FreeAlgebra.ι ℂ p := by
  change unop (FreeAlgebra.lift ℂ (fun q : Factor => op (FreeAlgebra.ι ℂ q))
    (FreeAlgebra.ι ℂ p)) = _
  rw [FreeAlgebra.lift_ι_apply]
  rfl

theorem reverseRaw_mul (P Q : Raw) : reverseRaw (P * Q) = reverseRaw Q * reverseRaw P := by
  change unop (FreeAlgebra.lift ℂ (fun q : Factor => op (FreeAlgebra.ι ℂ q)) (P * Q)) = _
  rw [map_mul,unop_mul]
  rfl

theorem reverseRaw_one : reverseRaw 1 = 1 := by
  change unop (FreeAlgebra.lift ℂ (fun q : Factor => op (FreeAlgebra.ι ℂ q)) 1) = _
  rw [map_one]
  rfl

theorem reverseRaw_word (l : List Factor) : reverseRaw (word l) = word l.reverse := by
  induction l with
  | nil => exact reverseRaw_one
  | cons p l ih =>
    rw [word_cons,reverseRaw_mul,ih,reverseRaw_generator,List.reverse_cons,word_append,word_one]

theorem reverseRaw_coeff (l : List Factor) (P : Raw) :
    coeff l (reverseRaw P) = coeff l.reverse P := by
  change coeffL l (reverseRaw P) = coeffL l.reverse P
  induction mem_word P using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hi hj => rw [map_add,map_add,map_add,hi,hj]
  | smul _ _ _ hi => rw [map_smul,map_smul,map_smul,hi]
  | mem _ h =>
    obtain ⟨u,rfl⟩ := h
    rw [reverseRaw_word]
    change coeff l (word u.reverse) = coeff l.reverse (word u)
    rw [coeff_word,coeff_word]
    have e : u.reverse = l ↔ u = l.reverse :=
      ⟨fun h => by rw [← h,List.reverse_reverse],fun h => by rw [h,List.reverse_reverse]⟩
    simp only [e]

theorem reverseRaw_refl (μ : Fin 4) (P : Raw) :
    reverseRaw (refl μ P) = refl μ (reverseRaw P) := by
  induction P using FreeAlgebra.induction with
  | grade0 z =>
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smulₛₗ, map_smul,
      map_smul, LinearMap.map_smulₛₗ,refl_one,reverseRaw_one,refl_one]
  | grade1 p =>
    rw [reverseRaw_generator,refl_ι]
    obtain ⟨⟨ds,ρ,σ⟩ | ⟨ds,α⟩,i⟩ := p <;> simp only [reflFactor,map_smul,map_sum,reverseRaw_generator]
  | mul P Q hp hq => rw [refl_mul,reverseRaw_mul,reverseRaw_mul,refl_mul,hp,hq]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]

theorem reverseRaw_par (P : Raw) : reverseRaw (par P) = par (reverseRaw P) := by
  induction P using FreeAlgebra.induction with
  | grade0 z => simp [Algebra.algebraMap_eq_smul_one,reverseRaw_one]
  | grade1 p => rw [reverseRaw_generator,par_ι,map_smul,reverseRaw_generator]
  | mul P Q hp hq => rw [map_mul,reverseRaw_mul,reverseRaw_mul,map_mul,hp,hq]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]

#print axioms XuGap.SelectedSector.reverseRaw
#print axioms XuGap.SelectedSector.reverseRaw_generator
#print axioms XuGap.SelectedSector.reverseRaw_mul
#print axioms XuGap.SelectedSector.reverseRaw_one
#print axioms XuGap.SelectedSector.reverseRaw_word
#print axioms XuGap.SelectedSector.reverseRaw_coeff
#print axioms XuGap.SelectedSector.reverseRaw_refl
#print axioms XuGap.SelectedSector.reverseRaw_par
end XuGap.SelectedSector
