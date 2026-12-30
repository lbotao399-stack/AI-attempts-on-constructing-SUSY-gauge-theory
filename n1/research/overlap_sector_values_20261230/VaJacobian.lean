import VaCharacter
import VaUnit
import GoT.Lib.Lorentz

/-!
# The spacetime integral is invariant under the spin cover
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

theorem integral_lorentz (A : SL2) (G : E4 → ℂ) :
    ∫ x, G (lorentz A x) = ∫ x, G x := by
  choose J j u using fun B => Lorentz.integral_lin (F := ℂ) (Lorentz.lorE B)
  have q (B : SL2) (F : E4 → ℂ) : ∫ x, F (lorentz B x) = (J B : ℂ) * ∫ x, F x := by
    rw [← Complex.real_smul]
    exact u B F
  obtain ⟨k,_,h,_⟩ := unit_test
  have r (B C : SL2) : (J (B*C) : ℂ) = (J B : ℂ) * (J C : ℂ) := by
    have m := q C (fun x => k (lorentz B x))
    simp_rw [Lorentz.lorentz_mul,q,h,mul_one] at m
    exact m.trans (mul_comm _ _)
  have t := character_trivial (fun B => (J B : ℂ)) (fun B => by change (J B : ℂ) ≠ 0; exact_mod_cast j B) r A
  rw [q,t,one_mul]

theorem integral_pb (A : SL2) (f : Test) : ∫ x, pb A f x = ∫ x, f x :=
  integral_lorentz A⁻¹ f

#print axioms SectorValue.integral_lorentz
#print axioms SectorValue.integral_pb
end SectorValue
