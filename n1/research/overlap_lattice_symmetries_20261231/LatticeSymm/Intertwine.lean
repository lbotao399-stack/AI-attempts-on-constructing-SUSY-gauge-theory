import LatticeSymm.Spin

/-! The quarter turn carries the reflecting axis with it, both on words and
on the coefficients of arbitrary test derivatives. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

namespace LatticeSymm

theorem reflect_row (μ : Fin 4) (ds : List (Fin 4)) (a : Fin 3) (v : Fin 4 → ℂ) :
    refl μ (∑ i, v i • FreeAlgebra.ι ℂ (.gluino ds i, a)) =
    sign μ ds • ∑ j, (∑ i, star (v i) * (chargeSpin * gammaSpin μ) i j) •
      FreeAlgebra.ι ℂ (.gluino ds j, a) := by
  simp only [map_sum, map_smulₛₗ, refl_ι, reflFactor_gluino, phase, one_mul,
    starRingEnd_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  ring

theorem raw_intertwine {ρ σ : Fin 4} (h : ρ ≠ σ) (P : Raw) :
    quarter ρ σ (refl ρ P) = refl σ (quarter ρ σ P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [refl_scalar, AlgHom.commutes, AlgHom.commutes, refl_scalar]
  | grade1 p =>
    obtain ⟨⟨ds, a, b⟩ | ⟨ds, i⟩, c⟩ := p
    · have e := sign_swap ρ σ (a :: b :: ds)
      simp only [List.map_cons] at e
      rw [refl_ι, reflFactor_curv, map_smul, quarter_ι, qFactor, map_smulₛₗ, starRingEnd_apply,
        sign_star, refl_ι, reflFactor_curv, e, smul_comm]
    · rw [refl_ι, reflFactor_gluino, map_smul, quarter_gluino, quarter_ι, qFactor, map_smulₛₗ,
        starRingEnd_apply, sign_star, reflect_row, sign_swap, phase, one_mul, smul_comm]
      simp only [Matrix.vecMul, dotProduct, spin_intertwine h]
  | mul P Q hP hQ => rw [refl_mul, map_mul, hQ, hP, map_mul, refl_mul]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]

theorem label_intertwine {ρ σ : Fin 4} (h : ρ ≠ σ) (V : Label) :
    lquarter ρ σ (lrefl ρ V) = lrefl σ (lquarter ρ σ V) := by
  obtain ⟨P, e⟩ := exists_raw V
  exact Subtype.ext (by rw [lquarter_mk ρ σ _ _ (lrefl_mk ρ V P e),
    lrefl_mk σ _ _ (lquarter_mk ρ σ V P e), raw_intertwine h])

theorem turned_coefficient (ρ σ : Fin 4) (F : Fam) (i N : ℕ) (ds : List (Fin 4)) :
    fquarter ρ σ F i N ds =
      sign ρ ds • quarter ρ σ (F i N (ds.map (Equiv.swap ρ σ))) := by
  rw [← sign_swap ρ σ ds]
  rfl

theorem field_intertwine {ρ σ : Fin 4} (h : ρ ≠ σ) (F : Fam) :
    fquarter ρ σ (frefl ρ F) = frefl σ (fquarter ρ σ F) := by
  funext i N
  ext1 ds
  have e : sign ρ (ds.map (Equiv.swap ρ σ)) = sign σ ds := by
    rw [Equiv.swap_comm]
    exact sign_swap σ ρ ds
  rw [turned_coefficient, frefl_apply, frefl_apply, turned_coefficient, map_smul, e,
    raw_intertwine h, map_smulₛₗ, starRingEnd_apply, sign_star, smul_comm]

end LatticeSymm

#print axioms LatticeSymm.reflect_row
#print axioms LatticeSymm.raw_intertwine
#print axioms LatticeSymm.label_intertwine
#print axioms LatticeSymm.turned_coefficient
#print axioms LatticeSymm.field_intertwine
