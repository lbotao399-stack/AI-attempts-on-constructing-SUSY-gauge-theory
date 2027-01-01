import ExactContacts.JetAverage
import ExactContacts.Covariance

/-! # Covariance on the actual list of test derivatives -/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
open LatticeCharacter Recon.Quarter OrderedIndex
namespace ExactContacts.Jet

variable {tr : Trajectory} {R : Renormalization tr}

theorem share_real (γ : Directions) : starRingEnd ℂ (share γ) = share γ := by
  simp [share]

theorem averaged_covariant (h : Covariant R) : Covariant (averaged R) := by
  constructor
  · intro μ V
    funext i N
    apply Finsupp.ext
    intro γ
    change (averaged R).ren i N (lrefl μ V) γ =
      sign μ γ • refl μ ((averaged R).ren i N V γ)
    rw [averaged_row,coefficient_refl h,sign_sort,averaged_row,map_smulₛₗ,share_real,smul_comm]
  intro V
  funext i N
  apply Finsupp.ext
  intro γ
  change (averaged R).ren i N (lpar V) γ = par ((averaged R).ren i N V γ)
  rw [averaged_row,coefficient_par h,averaged_row,map_smul]

theorem averaged_aligned (h : Aligned R) : Aligned (averaged R) := by
  intro i N V γ
  rw [averaged_row,map_smul,h,averaged_row]

def PlaneLaw (R : Renormalization tr) : Prop :=
  ∀ ρ σ : Fin 4, ρ ≠ σ → ∀ i N V γ,
    R.ren i N (lquarter ρ σ V) (sort γ) =
      sign σ (γ.map (Equiv.swap ρ σ)) • quarter ρ σ (R.ren i N V (sort (γ.map (Equiv.swap ρ σ))))

theorem averaged_quarter (h : PlaneLaw R) : QuarterCovariant (averaged R) := by
  intro ρ σ a V
  funext i N
  apply Finsupp.ext
  intro γ
  let δ := γ.map (Equiv.swap ρ σ)
  change (averaged R).ren i N (lquarter ρ σ V) γ =
    sign σ δ • quarter ρ σ ((averaged R).ren i N V δ)
  have t : share δ = share γ := by rw [share,share,card_map]
  rw [averaged_row,h _ _ a,averaged_row,t,map_smul,smul_comm]

end ExactContacts.Jet
