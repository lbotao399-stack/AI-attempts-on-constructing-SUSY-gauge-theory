import ExactContacts.MassOnLinks

/-!
# Domination of the complex pair by nonnegative profiles

Termwise comparison occurs on the original gauge fields, with the
same Pfaffian and four spin rows. There is no triangle inequality
between the two subtractions defining one mark.
-/

noncomputable section
open scoped ComplexOrder
open MeasureTheory LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Marked

theorem norm_re {z : ℂ} (a : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨p,h⟩ := Complex.nonneg_iff.mp a
  exact (congrArg norm (Complex.ext rfl h : (z.re : ℂ) = z)).symm.trans
    (Complex.norm_of_nonneg p)

theorem norm_sum {I : Type} [Fintype I] {a b : I → ℂ}
    (t : ∀ i, ‖a i‖ ≤ (b i).re) : ‖∑ i, a i‖ ≤ (∑ i, b i).re := by
  rw [Complex.re_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => t i))

variable {P : Programme} {X : Auxiliary P} (i N : ℕ) {f g F G : GoT.Test}
  (t : Profiles X.d F G)
  (p : ∀ x, ‖f x‖ ≤ (F x).re) (q : ∀ y, ‖g y‖ ≤ (G y).re)

include t p q

theorem dominated_term {β : ℝ} {U : Config (X.size N)} (h : Magnetic.gaugeDensity β U ≠ 0)
    (y z : Site (2*X.size N)) (c e : Fin 3) :
    ‖contribution X N f g (Magnetic.overlap U) y z c e‖ ≤
      (contribution X N F G (Magnetic.overlap U) y z c e).re := by
  rw [← norm_re (nonnegative t h y z c e)]
  simp only [contribution,norm_mul,norm_re (t.left _),norm_re (t.right _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (p _) (q _) (norm_nonneg _)
    (Complex.nonneg_iff.mp (t.left _)).1) (norm_nonneg _)

theorem dominated_density (U : Config (X.size N)) :
    ‖density X i N f g U‖ ≤ (density X i N F G U).re := by
  by_cases h : Magnetic.gaugeDensity (P.tr.β i N) U = 0
  · simp [density,h]
  rw [density,density,norm_mul,Complex.norm_of_nonneg (Recon.Flux.density_nonneg _ _),
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,expand,expand]
  exact mul_le_mul_of_nonneg_left
    (norm_sum fun _ => norm_sum fun _ => norm_sum fun _ => norm_sum fun _ =>
      dominated_term N t p q h _ _ _ _) (Recon.Flux.density_nonneg _ _)

theorem dominated_integral :
    ‖Magnetic.integral (P.tr.β i N) 0 (fun U => smear X i N f U * smear X i N g U)‖ ≤
      (X.Z i N * P.tr.a N)^2 * total X i N F G := by
  unfold Magnetic.integral total
  simp only [density_eq,integral_const_mul,norm_mul,Complex.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le (finite X i N F G)
      (.of_forall (dominated_density i N t p q))) (sq_nonneg _)

end ExactContacts.Marked
