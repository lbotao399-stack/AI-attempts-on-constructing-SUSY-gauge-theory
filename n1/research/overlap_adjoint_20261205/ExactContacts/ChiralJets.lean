import ExactContacts.Chirality
import SectorGap.JetChoice

/-! # The minimal grouped representative commutes with the chiral generator -/

noncomputable section
open LatticeGap LatticeCharacter SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

theorem phase_star (p : Factor) :
    starRingEnd ℂ (factorPhase p) * factorPhase p = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm]
  norm_num

theorem stable_chiral : Stable rawQuarter.toLinearMap := by
  have a : LetterAction rawQuarter.toLinearMap false (Equiv.refl _) := by
    refine ⟨map_one rawQuarter,map_mul rawQuarter,fun p => ?_⟩
    rw [AlgHom.toLinearMap_apply,rawQuarter_gen]
    exact Submodule.smul_mem _ _ (extent_atom (by simp [mark,rename]))
  refine a.stable ?_ (fun _ => rfl) (fun _ h => rawQuarter_zero h)
  intro p q
  rw [AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,rawQuarter_gen,rawQuarter_gen,
    map_smulₛₗ pairing,LinearMap.smul_apply,map_smul]
  change _ • _ • pairing (Jets.letter p) (Jets.letter q) = _
  rw [atom_pair,smul_eq_mul,smul_eq_mul,← mul_assoc]
  split_ifs with h
  · rw [h,phase_star,one_mul]
  · rw [mul_zero]

theorem best_chiral (P : Raw) : best (rawQuarter P) = rawQuarter (best P) :=
  stable_chiral.commute P

variable {tr : Trajectory} (R : Renormalization tr)

theorem adjust_rotate : adjust (rotate R) = rotate (adjust R) :=
  eq_ren fun i N V γ => best_chiral (R.ren i N V γ)

theorem adjust_turn
    (h : ∀ i N V γ, rawQuarter (R.ren i N V γ) = R.ren i N (lQuarter V) γ)
    (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    rawQuarter ((adjust R).ren i N V γ) = (adjust R).ren i N (lQuarter V) γ := by
  rw [adjust_apply,← best_chiral,h,adjust_apply]

end ExactContacts
