import ExactContacts.JetSymmetry
import ExactContacts.JetSplit

/-! # A total derivative in the sorted coordinates -/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap Recon.Quarter TotalJets
namespace ExactContacts.Jet

theorem insert_read (μ : Fin 4) (F : Fam) (i N : ℕ) (γ : Directions) :
    S μ F i N (sort γ) =
      if μ-1 ∈ γ then -F i N (sort (γ.erase (μ-1))) else 0 := by
  change ((-1:ℂ) • (push μ F i N)) (sort γ) = _
  rw [neg_one_smul,Finsupp.neg_apply]
  split
  · next h =>
      have e : sort γ = put μ (sort (γ.erase (μ-1))) :=
        sort_eq (List.perm_cons_erase h)
      rw [e,push_at]
  next h =>
    have z : sort γ ∉ Set.range (put μ) := by
      rintro ⟨δ,e⟩
      apply h
      apply (perm γ).mem_iff.mp
      rw [← e]
      exact (List.perm_orderedInsert (· ≤ ·) (μ-1) δ).mem_iff.mpr (List.mem_cons_self ..)
    rw [push_miss F i N z,neg_zero]

def Turned (ρ σ : Fin 4) (F G : Fam) : Prop :=
  ∀ i N γ, G i N (sort γ) =
    sign σ (γ.map (Equiv.swap ρ σ)) • quarter ρ σ (F i N (sort (γ.map (Equiv.swap ρ σ))))

variable {ρ σ : Fin 4} {F G : Fam}

theorem erase_sign {x : Fin 4} {δ : Directions} (h : x ∈ δ) :
    sign σ δ = (dirSign σ x : ℂ) * sign σ (δ.erase x) := by
  rw [← sign_cons]
  exact congrArg (fun n : ℕ => (-1:ℂ)^n) ((List.perm_cons_erase h).count_eq σ)

theorem turned_shift (h : Turned ρ σ F G) (μ : Fin 4) :
    Turned ρ σ (S μ F) ((dirSign σ (μ-1) : ℂ) • S (axis ρ σ μ) G) := by
  intro i N γ
  let u := Equiv.swap ρ σ
  have b : axis ρ σ μ - 1 = u (μ-1) := add_sub_cancel_right _ _
  have e : μ-1 ∈ γ.map u ↔ u (μ-1) ∈ γ := by
    rw [List.mem_map]
    constructor
    · rintro ⟨x,p,rfl'⟩
      rw [← rfl',show u (u x) = x from Equiv.swap_apply_self ..]
      exact p
    exact fun v => ⟨_,v,Equiv.swap_apply_self ..⟩
  change ((dirSign σ (μ-1):ℂ) • S (axis ρ σ μ) G i N) (sort γ) =
    sign σ (γ.map u) • quarter ρ σ (S μ F i N (sort (γ.map u)))
  rw [Finsupp.smul_apply,insert_read,insert_read,b]
  simp only [e]
  split
  · next c =>
      rw [h i N _,show (γ.erase (u (μ-1))).map u = (γ.map u).erase (μ-1) by
        rw [List.map_erase u.injective,show u (u (μ-1)) = μ-1 from Equiv.swap_apply_self ..],
        erase_sign (σ:=σ) (e.mpr c),map_neg,smul_neg,smul_neg,mul_smul]
  rw [map_zero,smul_zero,smul_zero]

end ExactContacts.Jet
