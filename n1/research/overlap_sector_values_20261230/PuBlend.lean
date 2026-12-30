import PuParts

/-!
# Testing a convex decomposition against all polynomial squares
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

variable {F G : localPoly T →ₗ[ℂ] ℂ}

theorem sliced (p : Positive T F) (q : Positive T G) {t : ℝ} (h : 0 < t) (l : t < 1)
    (w : ∀ A, omega T A = (t : ℂ) * F A + (1 - (t : ℂ)) * G A) :
    Domination T ((t : ℂ) • F) 1 := by
  intro A D d X e
  obtain ⟨f,u⟩ := p A D d X e
  obtain ⟨g,v⟩ := q A D d X e
  have r := congrArg Complex.re ((omega_sq (T := T) (A := A) (D := D) d e).symm.trans (w X))
  rw [Complex.ofReal_re] at r
  simp [Complex.mul_re] at r
  simp only [LinearMap.smul_apply,smul_eq_mul,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,f,mul_zero,zero_mul,sub_zero,add_zero,one_mul]
  exact ⟨trivial,mul_nonneg h.le u,by rw [r];exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr l.le) v)⟩

theorem parts_extreme (n : ‖(T.Ω : T.H)‖ = 1) (u : Parts T) :
    Extreme T := by
  intro F G p q t h l w
  obtain ⟨r,_,_,e⟩ := u _ _ zero_le_one (sliced p.1 q.1 h l w)
  have b : (t : ℂ) = r := by
    have y := e (ident T)
    change (t : ℂ) * F (ident T) = (r : ℂ) * omega T (ident T) at y
    rwa [p.2 _ rfl,omega_one n (I := ident T) rfl,mul_one,mul_one] at y
  have k : (1 : ℂ) - (t : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast l.ne')
  ext A
  apply mul_left_cancel₀ k
  have y := e A
  change (t : ℂ) * F A = (r : ℂ) * omega T A at y
  rw [← b] at y
  have z := mul_left_cancel₀ (show (t : ℂ) ≠ 0 by exact_mod_cast h.ne') y
  have v : omega T A = (t : ℂ) * F A + (1 - (t : ℂ)) * G A := w A
  rw [← z] at v
  linear_combination v

#print axioms SectorPurity.sliced
#print axioms SectorPurity.parts_extreme
end SectorPurity
