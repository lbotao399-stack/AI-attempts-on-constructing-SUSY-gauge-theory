import ExactContacts.JetOrbit

/-! # Restoring the original list convention with the exact power bounds -/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
namespace ExactContacts.Jet

abbrev Rows := Directions →₀ Raw

def spread : Module.End ℂ Rows where
  toFun F := Finsupp.onFinset (F.support.biUnion orbit)
    (fun γ => share γ • F (sort γ)) (by
      intro γ h
      refine Finset.mem_biUnion.mpr ⟨sort γ,Finsupp.mem_support_iff.mpr ?_,member.mpr (perm γ).symm⟩
      exact fun e => h (by simp [e]))
  map_add' F G := by ext1 γ; exact smul_add _ _ _
  map_smul' c F := by ext1 γ; exact smul_comm (share γ) c (F (sort γ))

theorem spread_apply (F : Rows) (γ : Directions) :
    spread F γ = share γ • F (sort γ) := rfl

theorem spread_initial (P : Raw) :
    spread (Finsupp.single [] P) = Finsupp.single [] P := by
  ext1 γ
  rw [spread_apply,Finsupp.single_apply,Finsupp.single_apply]
  cases γ with
  | nil => simp [share,orbit,sort]
  | cons x l =>
    have e : [] ≠ sort (x::l) := by
      intro a
      have h := (perm (x::l)).length_eq
      rw [← a] at h
      simp at h
    simp [e]

variable {tr : Trajectory} (R : Renormalization tr)

def averaged : Renormalization tr where
  ren i N := spread.comp (R.ren i N)
  ren_dim i N n V h γ := by
    change spread (R.ren i N V) γ ∈ _
    rw [spread_apply,← (perm γ).length_eq]
    exact Submodule.smul_mem _ _ (R.ren_dim i N n V h (sort γ))
  ren_bound n V h γ u ε e := by
    obtain ⟨C,t⟩ := R.ren_bound n V h (sort γ) u ε e
    refine ⟨‖share γ‖ * C,fun i N => ?_⟩
    change ‖coeff u (spread (R.ren i N V) γ)‖ ≤ _
    rw [spread_apply,coeff_smul,norm_mul,mul_assoc,← (perm γ).length_eq]
    exact mul_le_mul_of_nonneg_left (t i N) (norm_nonneg _)

theorem averaged_row (i N : ℕ) (V : Label) (γ : Directions) :
    (averaged R).ren i N V γ = share γ • R.ren i N V (sort γ) := rfl

theorem averaged_initial (i N : ℕ) (V : Label) (P : Raw)
    (a : R.ren i N V = Finsupp.single [] P) :
    (averaged R).ren i N V = Finsupp.single [] P := by
  change spread (R.ren i N V) = _
  rw [a,spread_initial]

end ExactContacts.Jet
