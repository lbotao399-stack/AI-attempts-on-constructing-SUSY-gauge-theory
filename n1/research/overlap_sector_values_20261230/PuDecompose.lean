import PuNormalize

/-!
# Recovering the summands in a positive decomposition of the vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

theorem decompose {F G : localPoly T →ₗ[ℂ] ℂ} {r t : ℝ}
    (u : Extreme T) (p : Positive T F) (q : Positive T G) (h : 0 < r) (k : 0 < t)
    (m : F (ident T) = r) (l : G (ident T) = t)
    (e : ∀ A, F A + G A = ((r : ℂ) + (t : ℂ)) * omega T A) :
    ∀ A, F A = (r : ℂ) * omega T A := by
  have b := add_pos h k
  have x : (r : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have y : (t : ℂ) ≠ 0 := by exact_mod_cast k.ne'
  have z : (r : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast b.ne'
  let a := r / (r+t)
  have j : 0 < a := div_pos h b
  have i : a < 1 := (div_lt_one b).mpr (lt_add_of_pos_right r k)
  have w (A : localPoly T) :
      omega T A = (a : ℂ) * normalized T F r A + (1 - (a : ℂ)) * normalized T G t A := by
    change _ = ((r / (r+t) : ℝ) : ℂ) * ((r : ℂ)⁻¹ * F A) +
      (1 - ((r / (r+t) : ℝ) : ℂ)) * ((t : ℂ)⁻¹ * G A)
    rw [Complex.ofReal_div,Complex.ofReal_add]
    calc
      _ = (F A + G A) / ((r : ℂ) + t) := by rw [e,mul_div_cancel_left₀ _ z]
      _ = _ := by field_simp;ring
  have f := u _ _ (normal_state p h m) (normal_state q k l) a j i w
  intro A
  have d : omega T A = normalized T F r A := by
    have v := w A
    rw [← f] at v
    exact v.trans (by ring)
  rw [d]
  exact (mul_inv_cancel_left₀ x (F A)).symm

#print axioms SectorPurity.decompose
end SectorPurity
