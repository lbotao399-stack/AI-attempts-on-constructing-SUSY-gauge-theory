import ExactContacts.Invisible
import ExactContacts.Physical

/-!
# Obstruction to an exact fieldwise replacement, at doubled weight fourteen

On two configurations in the open gauge support, all ordinary raw
polynomials have equal scalar component. The ordered crossed singlet
has different scalar components. The quantitative separation is uniform
in the coupling and the even size in lattice units.
-/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualU2GaugeMass
namespace ExactContacts

/-- Degree zero in the free gluino slots. -/
def scalarPart {X : Type} : FreeAlgebra ℂ X →ₐ[ℂ] ℂ :=
  FreeAlgebra.lift ℂ (fun _ => 0)

theorem scalar_letter {X : Type} (p : X) :
    scalarPart (FreeAlgebra.ι ℂ p) = 0 := FreeAlgebra.lift_ι_apply _ _

variable {n : ℕ} [NeZero n]

theorem scalar_stripe (he : Even n) (a : ℝ) (u : SU2) (x : Site n) (P : Raw) :
    scalarPart (polyAt a (alternating n u) x P) = scalarPart P := by
  suffices h : scalarPart.comp (polyAt a (alternating n u) x) = scalarPart from
    DFunLike.congr_fun h P
  apply FreeAlgebra.hom_ext
  funext p
  rw [Function.comp_apply, AlgHom.comp_apply, polyAt, FreeAlgebra.lift_ι_apply, map_smul,
    Function.comp_apply, scalar_letter]
  rcases p with ⟨(_|_),_⟩
  · simp only [factorAt, stripe_derivatives he, map_zero, smul_zero]
  · simp only [factorAt, row, map_sum, map_smul, scalar_letter, smul_zero, Finset.sum_const_zero]

theorem stripe_identity (n : ℕ) : alternating n 1 = identityConfig n := by
  ext1 l
  simp [alternating, identityConfig]

def orderedTest (a : ℝ) (U : Config n) (x : Site n) : Obs n :=
  wick (fun _ => true) (charge (n := n)) (polyAt a U x (crossedField 0 1 1 0))

theorem stripe_test (hn : 4 ≤ n) (he : Even n) {a : ℝ} (ha : 0 < a) (u : SU2)
    (x : Site n) :
    scalarPart (orderedTest a (alternating n u) x) =
      -((a ^ (-7 : ℝ) : ℝ) : ℂ) *
        ((3/4 : ℂ) - ((4 - traceReal (fundamental u) ^ 2 : ℝ) : ℂ) / 4) := by
  rw [orderedTest, ordered_singlet hn ha _ _ (by decide : (0 : Fin 4) ≠ 1),
    stripe_value he, map_sub, scalar_stripe he, map_smul, map_one]
  have h : scalarPart (crossedField 0 1 1 0) = 0 := by
    simp only [crossedField, singlet, map_sum, map_mul, scalar_letter, zero_mul, Finset.sum_const_zero]
  rw [h, smul_eq_mul, chargeSpin_literal, show
    (!![0,-1,0,0;1,0,0,0;0,0,0,1;0,0,-1,0] : Matrix (Fin 4) (Fin 4) ℂ) 1 0 = 1 from rfl,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- An exact two-point certificate, independent of the candidate and its degree. -/
theorem stripe_separation (hn : 4 ≤ n) (he : Even n) {a : ℝ} (ha : 0 < a)
    (β : ℝ) (x : Site n) :
    ∃ U V : Config n, 0 < gaugeDensity β U ∧ 0 < gaugeDensity β V ∧
      (∀ P : Raw, scalarPart (polyAt a U x P) = scalarPart (polyAt a V x P)) ∧
      scalarPart (orderedTest a U x) - scalarPart (orderedTest a V x) =
        ((a ^ (-7 : ℝ) : ℝ) : ℂ) * (4000000 / 1000002000001 : ℂ) := by
  obtain ⟨u,h,hv⟩ := witness
  refine ⟨alternating n u, alternating n 1, stripe_positive he u h β, ?_,
    fun P => by rw [scalar_stripe he, scalar_stripe he], ?_⟩
  · rw [stripe_identity]; exact identity_gauge_positive β
  have e : traceReal (fundamental 1) = 2 := by
    change traceReal (1 : Mat2) = 2
    norm_num [traceReal, Matrix.trace, Fin.sum_univ_two]
  rw [stripe_test hn he ha, stripe_test hn he ha, e, hv]
  norm_num
  ring

/-- Any constant subtraction is included by taking a constant term in `P`. -/
theorem obstruction (hn : 4 ≤ n) (he : Even n) {a : ℝ} (ha : 0 < a)
    (β : ℝ) (x : Site n) (P : Raw) :
    ∃ U : Config n, 0 < gaugeDensity β U ∧
      a ^ (-7 : ℝ) * (2000000 / 1000002000001 : ℝ) ≤
      ‖scalarPart (orderedTest a U x - polyAt a U x P)‖ := by
  obtain ⟨U,V,hu,hv,k,t⟩ := stripe_separation hn he ha β x
  have r : scalarPart (orderedTest a U x - polyAt a U x P) -
      scalarPart (orderedTest a V x - polyAt a V x P) =
      ((a ^ (-7 : ℝ) : ℝ) : ℂ) * (4000000 / 1000002000001 : ℂ) := by
    rw [map_sub, map_sub, k P, sub_sub_sub_cancel_right, t]
  have b := norm_sub_le (scalarPart (orderedTest a U x - polyAt a U x P))
    (scalarPart (orderedTest a V x - polyAt a V x P))
  rw [r, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)] at b
  norm_num at b
  by_cases f : a ^ (-7 : ℝ) * (2000000 / 1000002000001 : ℝ) ≤
      ‖scalarPart (orderedTest a U x - polyAt a U x P)‖
  · exact ⟨U,hu,f⟩
  · exact ⟨V,hv,by rw [map_sub] at f ⊢; linarith only [b, f]⟩

theorem no_exact_raw (hn : 4 ≤ n) (he : Even n) {a : ℝ} (ha : 0 < a)
    (β : ℝ) (x : Site n) :
    ¬ ∃ P : Raw, ∀ U : Config n, 0 < gaugeDensity β U →
      orderedTest a U x = polyAt a U x P := by
  rintro ⟨P,h⟩
  obtain ⟨U,hu,e⟩ := obstruction hn he ha β x P
  rw [h U hu, sub_self, map_zero, norm_zero] at e
  exact (not_lt_of_ge e) (by positivity)

end ExactContacts
