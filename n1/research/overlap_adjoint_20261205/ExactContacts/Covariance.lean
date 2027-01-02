import ExactContacts.MirrorUnits
import ExactContacts.Bridge

/-!
# The two symmetry clauses for the very same scalar correction

The reflection sign on the test derivative is independent of the
signs on the derivatives in the field polynomial.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
namespace ExactContacts

theorem parity_reflections (P : Raw) :
    par P = refl 0 (refl 1 (refl 0 (refl 1 P))) := by
  rw [refl_comm (show (0 : Fin 4) ≠ 1 by decide),refl_refl,refl_refl]

theorem parity_plain (a : ℝ) (P : Raw) : plainAt a (par P) = par (plainAt a P) := by
  simp only [parity_reflections,mirror_plain]

theorem parity_scalar (a : ℝ) (P : Raw) : unitAt a (par P) = unitAt a P := by
  simp only [parity_reflections,mirror_scalar,star_star]

variable {tr : Trajectory} {R : Renormalization tr}

theorem coefficient_refl (c : Covariant R) (μ : Fin 4) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    R.ren i N (lrefl μ V) γ = sign μ γ • refl μ (R.ren i N V γ) :=
  DFunLike.congr_fun (congrFun (congrFun (c.refl μ V) i) N) γ

theorem coefficient_par (c : Covariant R) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    R.ren i N (lpar V) γ = par (R.ren i N V γ) :=
  DFunLike.congr_fun (congrFun (congrFun (c.par V) i) N) γ

theorem ordinary_covariant (c : Covariant R) : Covariant (ordinary R) := by
  constructor
  · intro μ V
    funext i N
    apply Finsupp.ext
    intro γ
    change (ordinary R).ren i N (lrefl μ V) γ =
      sign μ γ • refl μ ((ordinary R).ren i N V γ)
    rw [ordinary_row,coefficient_refl c,map_smul,mirror_plain,ordinary_row]
  · intro V
    funext i N
    apply Finsupp.ext
    intro γ
    change (ordinary R).ren i N (lpar V) γ = par ((ordinary R).ren i N V γ)
    rw [ordinary_row,coefficient_par c,parity_plain,ordinary_row]

theorem jet_mirror (c : Covariant R) (μ : Fin 4) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    unitJet R i N (lrefl μ V) γ = sign μ γ * star (unitJet R i N V γ) := by
  rw [jet_row,coefficient_refl c,map_smul,mirror_scalar,jet_row,smul_eq_mul]

theorem jet_odd (c : Covariant R) (V : Label) (v : lpar V = -V) (i N : ℕ) :
    unitJet R i N V = 0 := by
  have h : unitJet R i N (lpar V) = unitJet R i N V := by
    apply Finsupp.ext
    intro γ
    rw [jet_row,coefficient_par c,parity_scalar,jet_row]
  rw [v,map_neg] at h
  apply Finsupp.ext
  intro γ
  have e := DFunLike.congr_fun h γ
  rw [Finsupp.neg_apply] at e
  rw [Finsupp.zero_apply]
  linear_combination -(1/2 : ℂ) * e

variable {k : ℕ → ℕ → Label → List (Fin 4) →₀ ℂ}

theorem sub_mirror (c : Covariant R)
    (h : ∀ μ i N V γ, k i N (lrefl μ V) γ = sign μ γ * star (k i N V γ))
    (μ : Fin 4) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (k i N (lrefl μ V) - unitJet R i N (lrefl μ V)) γ =
      sign μ γ * star ((k i N V - unitJet R i N V) γ) := by
  rw [Finsupp.sub_apply,h,jet_mirror c,Finsupp.sub_apply,star_sub,mul_sub]

theorem sub_odd (c : Covariant R) (h : ∀ V, lpar V = -V → ∀ i N, k i N V = 0)
    (V : Label) (e : lpar V = -V) (i N : ℕ) :
    k i N V - unitJet R i N V = 0 := by
  rw [h V e,jet_odd c V e,sub_zero]

end ExactContacts
