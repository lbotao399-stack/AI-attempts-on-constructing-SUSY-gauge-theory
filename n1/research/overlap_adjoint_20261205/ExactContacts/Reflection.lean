import ExactContacts.KernelSymmetry
import ExactContacts.Reverse
import ExactContacts.Spin

/-! # Reflection of the actual within-field pairing -/

noncomputable section
open LatticeGap LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01 SectorGap.LocalOrder
namespace ExactContacts

def mirrorSlot : Factor → Fin 4 → Factor
  | (.curv ds ρ σ,i), _ => (.curv ds ρ σ,i)
  | (.gluino ds _,i), j => (.gluino ds j,i)

def mirrorRow (μ : Fin 4) : Factor → Fin 4 → ℂ
  | (.curv ds ρ σ,_), j => if j = 0 then sign μ (ρ :: σ :: ds) else 0
  | (.gluino ds α,_), j => sign μ ds * (chargeSpin * gammaSpin μ) α j

theorem mirror_letter (μ : Fin 4) (p : Factor) :
    refl μ (FreeAlgebra.ι ℂ p) = form (mirrorRow μ p) (mirrorSlot p) := by
  rw [refl_ι]
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),i⟩
  · simp [reflFactor,form,mirrorSlot,mirrorRow,ite_smul]
  · simp only [reflFactor,form,mirrorSlot,mirrorRow,phase,one_mul,Finset.smul_sum,mul_smul]

theorem mirror_pair (μ : Fin 4) (p q : Factor) :
    star (Wick.pairing p q) =
      ∑ j, mirrorRow μ q j * column Wick.pairing (mirrorRow μ p) (mirrorSlot p) (mirrorSlot q j) := by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩ <;> rcases q with ⟨(⟨es,γ,δ⟩|⟨es,β⟩),b⟩ <;>
    try simp [column_apply,mirrorSlot,Wick.pairing,Wick.metric]
  by_cases d : a = b
  · subst b
    simp only [if_true,mirrorRow,starRingEnd_apply,star_mul',real_kernel,symmetric_kernel es ds]
    rw [← reflected_spin μ α β,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination -((chargeSpin * gammaSpin μ) β j * (chargeSpin * gammaSpin μ) α i *
      chargeSpin j i) * pair_sign ds es μ
  simp [d,Ne.symm d]

theorem mirror_wick (μ : Fin 4) (P : Raw) :
    wick fermion Wick.pairing (refl μ P) = refl μ (wick fermion Wick.pairing P) := by
  have p : ∀ y i, fermion (mirrorSlot y i) = fermion y := by
    rintro ⟨(_|_),_⟩ _ <;> rfl
  exact (form_reversal pairing_supported (mirrorRow μ) mirrorSlot
    (refl_one μ) (refl_mul μ) p (mirror_letter μ) (mirror_pair μ)).reflect_wick P

theorem mirror_correct (μ : Fin 4) (P : Raw) :
    Wick.correct (refl μ P) = refl μ (Wick.correct P) := by
  have e := mirror_wick μ (Wick.correct P)
  rw [wick_correct] at e
  rw [← e,correct_wick]

end ExactContacts
