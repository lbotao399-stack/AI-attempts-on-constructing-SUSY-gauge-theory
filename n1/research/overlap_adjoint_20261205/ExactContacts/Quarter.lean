import ExactContacts.QuarterSpin
import ExactContacts.Inverse

/-! # The rotation acts on the physical coefficients and on the unit term -/

noncomputable section
open LatticeGap LatticeDag.Symmetry Recon.Quarter SectorGap.LocalOrder
open SectorGap.LocalOrder.Wick (scaleBy clean constant)
namespace ExactContacts

def turnSlot (ρ σ : Fin 4) : Factor → Fin 4 → Factor
  | (.curv ds μ ν,i), _ =>
    (.curv (ds.map (Equiv.swap ρ σ)) (Equiv.swap ρ σ μ) (Equiv.swap ρ σ ν),i)
  | (.gluino ds _,i), j => (.gluino (ds.map (Equiv.swap ρ σ)) j,i)

def turnRow (ρ σ : Fin 4) : Factor → Fin 4 → ℂ
  | (.curv ds μ ν,_), j => if j = 0 then sign σ (μ :: ν :: ds) else 0
  | (.gluino ds α,_), j => sign σ ds * spinT ρ σ α j

theorem turn_letter (ρ σ : Fin 4) (p : Factor) :
    quarter ρ σ (FreeAlgebra.ι ℂ p) = form (turnRow ρ σ p) (turnSlot ρ σ p) := by
  rw [quarter_ι]
  rcases p with ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),i⟩
  · simp [qFactor,form,turnSlot,turnRow,ite_smul]
  · simp only [qFactor,form,turnSlot,turnRow,Finset.smul_sum,mul_smul]

variable {ρ σ : Fin 4}

theorem turn_pair (h : ρ ≠ σ) (p q : Factor) :
    Wick.pairing p q =
      ∑ j, turnRow ρ σ q j * contract Wick.pairing (turnRow ρ σ p) (turnSlot ρ σ p)
        (turnSlot ρ σ q j) := by
  rcases p with ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),a⟩ <;> rcases q with ⟨(⟨es,γ,δ⟩|⟨es,β⟩),b⟩ <;>
    try simp [contract_apply,turnSlot,Wick.pairing,Wick.metric]
  by_cases d : a = b
  · subst b
    simp only [if_true,turnRow,permute_kernel]
    rw [← turned_spin h α β,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination -(spinT ρ σ β j * spinT ρ σ α i *
      XuGap.ActualFiniteSU2OverlapU01.chargeSpin i j) * pair_sign ds es σ
  simp [d]

theorem turn_wick (h : ρ ≠ σ) (P : Raw) :
    wick fermion Wick.pairing (quarter ρ σ P) = quarter ρ σ (wick fermion Wick.pairing P) := by
  have p : ∀ y i, fermion (turnSlot ρ σ y i) = fermion y := by
    rintro ⟨(_|_),_⟩ _ <;> rfl
  exact (form_substitution (turnRow ρ σ) (turnSlot ρ σ) p (turn_letter ρ σ)
    (turn_pair h)).wick_map P

theorem turn_unit (a s : ℝ) (ρ σ : Fin 4) (p : Factor) :
    scaleBy a s (qFactor ρ σ p) = Wick.unit a s p.1.weight • qFactor ρ σ p := by
  rcases p with ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),i⟩
  · simp only [qFactor,map_smul,Wick.scaleBy_letter,Letter.weight,List.length_map]
    exact smul_comm ..
  · simp only [qFactor,map_smul,map_sum,Wick.scaleBy_letter,Letter.weight,List.length_map,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm (Wick.unit a s _)]
    congr 1
    exact smul_comm ..

theorem turn_scale (a s : ℝ) (ρ σ : Fin 4) (P : Raw) :
    scaleBy a s (quarter ρ σ P) = quarter ρ σ (scaleBy a s P) := by
  induction P using by_letters with
  | one => simp only [map_one]
  | cons x Q ih =>
    rw [map_mul,map_mul,ih,quarter_ι,turn_unit,map_mul,map_mul,Wick.scaleBy_letter,
      map_smul,quarter_ι]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | smul c P hp => rw [map_smul,map_smul,map_smul,map_smul,hp]

theorem turn_constant (ρ σ : Fin 4) (P : Raw) :
    constant (quarter ρ σ P) = constant P := by
  induction P using by_letters with
  | one => rw [map_one]
  | cons x Q _ =>
    rw [map_mul,map_mul,turn_letter]
    simp only [form,map_sum,map_smul,map_mul,Wick.constant,FreeAlgebra.lift_ι_apply,
      zero_mul,smul_zero,Finset.sum_const_zero]
  | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | smul c P hp => rw [map_smul,map_smul,map_smul,hp]

theorem turn_clean (ρ σ : Fin 4) (P : Raw) :
    clean (quarter ρ σ P) = quarter ρ σ (clean P) := by
  rw [Wick.clean_apply,Wick.clean_apply,map_sub,map_smul,map_one,turn_constant]

theorem quarter_plain (a : ℝ) (h : ρ ≠ σ) (P : Raw) :
    plainAt a (quarter ρ σ P) = quarter ρ σ (plainAt a P) := by
  rw [plain_apply,turn_scale,turn_wick h,turn_clean,turn_scale,plain_apply]

theorem quarter_scalar (a : ℝ) (h : ρ ≠ σ) (P : Raw) :
    unitAt a (quarter ρ σ P) = unitAt a P := by
  rw [unit_apply,turn_scale,turn_wick h,turn_constant,unit_apply]

end ExactContacts
