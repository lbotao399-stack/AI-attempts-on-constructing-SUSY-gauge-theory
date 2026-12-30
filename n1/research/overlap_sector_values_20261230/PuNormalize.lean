import PuParts

/-!
# Normalization of a positive functional of strictly positive mass
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

def normalized (T : Theory) (F : localPoly T →ₗ[ℂ] ℂ) (t : ℝ) :
    localPoly T →ₗ[ℂ] ℂ := ((t : ℂ)⁻¹) • F

theorem normal_state {F : localPoly T →ₗ[ℂ] ℂ} {t : ℝ}
    (p : Positive T F) (ht : 0 < t) (m : F (ident T) = t) :
    State T (normalized T F t) := by
  constructor
  · intro A D d X e
    obtain ⟨r,u⟩ := p A D d X e
    change (((t : ℂ)⁻¹) * F X).im = 0 ∧ 0 ≤ (((t : ℂ)⁻¹) * F X).re
    rw [← Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      r,mul_zero,zero_mul,add_zero,sub_zero]
    exact ⟨trivial,mul_nonneg (inv_nonneg.mpr ht.le) u⟩
  · intro I e
    have f : I = ident T := Subtype.ext e
    change ((t : ℂ)⁻¹) * F I = 1
    rw [f,m,inv_mul_cancel₀ (by exact_mod_cast ht.ne')]

theorem split_pos {F : localPoly T →ₗ[ℂ] ℂ} {c : ℝ} (h : Domination T F c) :
    Positive T (F + omega T) ∧ Positive T (((c + 1 : ℝ) : ℂ) • omega T - F) := by
  constructor
  · intro A D d X e
    obtain ⟨r,u,_⟩ := h A D d X e
    rw [LinearMap.add_apply,omega_sq (A := A) (D := D) d e,
      Complex.add_im,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,r,add_zero]
    exact ⟨rfl,add_nonneg u (sq_nonneg _)⟩
  · intro A D d X e
    obtain ⟨r,_,v⟩ := h A D d X e
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      omega_sq (A := A) (D := D) d e,← Complex.ofReal_mul,
      Complex.sub_im,Complex.sub_re,Complex.ofReal_im,Complex.ofReal_re,r,sub_zero]
    exact ⟨rfl,sub_nonneg.mpr (v.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))⟩

#print axioms SectorPurity.normalized
#print axioms SectorPurity.normal_state
#print axioms SectorPurity.split_pos
end SectorPurity
