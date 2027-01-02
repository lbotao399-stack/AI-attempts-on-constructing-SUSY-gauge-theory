import ExactContacts.Quarter
import ExactContacts.ChooseMap
import Recon.Stmt.Quarter
import LatticeCharacter.Spin

/-! # Spatial and chiral rotations on the same coefficients -/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap LatticeCharacter Recon.Quarter
open XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts

theorem spin_plane (ρ σ α β : Fin 4) :
    spinT ρ σ α β * spinPhase β = spinPhase α * spinT ρ σ α β := by
  have t : (gammaSpin σ * gammaSpin ρ) α β * spinPhase β =
      spinPhase α * (gammaSpin σ * gammaSpin ρ) α β := by
    simp only [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc,gamma_flip,← mul_assoc,mul_neg,gamma_flip]
    ring
  have h : (1 : Matrix (Fin 4) (Fin 4) ℂ) α β * spinPhase β =
      spinPhase α * (1 : Matrix (Fin 4) (Fin 4) ℂ) α β := by
    by_cases e : α = β <;> simp [Matrix.one_apply,e]
  rw [spinT,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,mul_assoc,sub_mul,h,t,mul_sub,
    mul_left_comm]
  ring

theorem phase_plane (ρ σ : Fin 4) (P : Raw) :
    rawQuarter (quarter ρ σ P) = quarter ρ σ (rawQuarter P) := by
  suffices h : rawQuarter.comp (quarter ρ σ) = (quarter ρ σ).comp rawQuarter from
    DFunLike.congr_fun h P
  apply FreeAlgebra.hom_ext
  funext p
  simp only [Function.comp_apply,AlgHom.comp_apply,rawQuarter_gen,quarter_ι,map_smul]
  rcases p with ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),i⟩
  · simp only [qFactor,map_smul,rawQuarter_gen,factorPhase,letterPhase,one_smul]
  simp only [qFactor,map_smul,map_sum,rawQuarter_gen,factorPhase,letterPhase,
    Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,spin_plane,mul_left_comm]

theorem label_plane (ρ σ : Fin 4) (V : Label) :
    lQuarter (lquarter ρ σ V) = lquarter ρ σ (lQuarter V) := by
  obtain ⟨P,e⟩ := exists_raw V
  apply Subtype.ext
  rw [lQuarter_mk _ _ (lquarter_mk _ _ _ _ e),lquarter_mk _ _ _ _ (lQuarter_mk _ _ e),
    phase_plane]

variable {tr : Trajectory} {R S : Renormalization tr}

theorem plane_row (c : QuarterCovariant R) {ρ σ : Fin 4} (h : ρ ≠ σ)
    (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    R.ren i N (lquarter ρ σ V) γ = sign σ (γ.map (Equiv.swap ρ σ)) •
      quarter ρ σ (R.ren i N V (γ.map (Equiv.swap ρ σ))) :=
  DFunLike.congr_fun (congrFun (congrFun (c _ _ h V) i) N) γ

theorem plane_rows (c : QuarterCovariant R)
    (A : ℕ → ℕ → Raw →ₗ[ℂ] Raw)
    (e : ∀ i N V γ, S.ren i N V γ = A i N (R.ren i N V γ))
    (p : ∀ i N ρ σ, ρ ≠ σ → ∀ P, A i N (quarter ρ σ P) = quarter ρ σ (A i N P)) :
    QuarterCovariant S := by
  intro ρ σ h V
  funext i N
  apply Finsupp.ext
  intro γ
  change S.ren i N (lquarter ρ σ V) γ = sign σ (γ.map (Equiv.swap ρ σ)) •
    quarter ρ σ (S.ren i N V (γ.map (Equiv.swap ρ σ)))
  rw [e,plane_row c h,map_smul,p i N _ _ h,e]

theorem chosen_quarter (h : QuarterCovariant R) : QuarterCovariant (chosen R) :=
  plane_rows h (fun _ _ => chooseRows) (chosen_row R) (fun _ _ _ _ d => choose_quarter d)

theorem ordinary_quarter (h : QuarterCovariant R) : QuarterCovariant (ordinary R) :=
  plane_rows h (fun _ N => plainAt (tr.a N)) (ordinary_row R) (fun _ N _ _ d =>
    quarter_plain (tr.a N) d)

theorem jet_quarter (c : QuarterCovariant R) {ρ σ : Fin 4} (h : ρ ≠ σ)
    (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    unitJet R i N (lquarter ρ σ V) γ = sign σ (γ.map (Equiv.swap ρ σ)) *
      unitJet R i N V (γ.map (Equiv.swap ρ σ)) := by
  rw [jet_row,plane_row c h,map_smul,quarter_scalar _ h,jet_row,smul_eq_mul]

end ExactContacts
