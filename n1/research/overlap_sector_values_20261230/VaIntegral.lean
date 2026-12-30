import VaEnergy
import VaCompress
import VaUnit

/-!
# All Schwartz matrix elements on fixed vectors are multiples of the integral
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

variable {v w : T.U.smooth}

theorem shift_coefficient (s : Translations T) (V : T.L) (hv : Fixed T v) (hw : Fixed T w)
    (y : E4) (f : Test) : coefficient T V v w (f.compSubConstCLM ℂ y) = coefficient T V v w f := by
  have e := s V y f (f.compSubConstCLM ℂ y) (fun x => by simp) v
  have p : (⟨T.U.trans y (v : T.H),PoincareRep.trans_mem v.2 y⟩ : T.U.smooth) = v :=
    Subtype.ext (hv y)
  rw [p] at e
  change ⟪(w : T.H),(T.field V _ v : T.H)⟫_ℂ = ⟪(w : T.H),(T.field V f v : T.H)⟫_ℂ
  rw [← e,Move.inner_trans,hw]

theorem integral_coefficient (s : Translations T) (b : OnFixed T) (V : T.L)
    (hv : Fixed T v) (hw : Fixed T w) {k : Test} (u : ∫ x, k x = 1) (f : Test) :
    ⟪(w : T.H),(T.field V f v : T.H)⟫_ℂ =
      (∫ x, f x) * ⟪(w : T.H),(T.field V k v : T.H)⟫_ℂ := by
  obtain ⟨C,r,d⟩ := coeff_bound b V hv w
  exact VacuumValue.eq_integral (coefficient T V v w)
    (VacuumValue.invariant_dt _ C r d (shift_coefficient s V hv hw)) k u f

theorem normalized (s : Translations T) (b : OnFixed T) {k : Test} (u : ∫ x, k x = 1) :
    Values T (proj T) (valueMap b k) := by
  intro V h v
  apply ext_inner_left ℂ
  intro w
  change ⟪w,(proj T (T.field V h (proj T v)) : T.H)⟫_ℂ =
    ⟪w,(∫ x, h x) • (proj T (T.field V k (proj T v)) : T.H)⟫_ℂ
  rw [inner_smul_right,proj_adj,proj_adj]
  exact integral_coefficient s b V (fixed_proj v) (fixed_proj w) u h

#print axioms SectorValue.shift_coefficient
#print axioms SectorValue.integral_coefficient
#print axioms SectorValue.normalized
end SectorValue
