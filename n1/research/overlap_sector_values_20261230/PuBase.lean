import PuClaim
import DmLaw

/-!
# Matrix coefficients and the vacuum functional
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

def functional (T : Theory) (B : T.H →L[ℂ] T.H) : localPoly T →ₗ[ℂ] ℂ where
  toFun A := ⟪(T.Ω : T.H),B (vac T A)⟫_ℂ
  map_add' A D := by rw [map_add,map_add,inner_add_right]
  map_smul' a A := by rw [map_smul,map_smul,inner_smul_right];rfl

def omega (T : Theory) : localPoly T →ₗ[ℂ] ℂ := functional T 1

def ident (T : Theory) : localPoly T := ⟨1,unit_poly T⟩

theorem omega_eval (A : localPoly T) :
    omega T A = ⟪(T.Ω : T.H),(A.val T.Ω : T.H)⟫_ℂ := rfl

theorem omega_one (n : ‖(T.Ω : T.H)‖ = 1) {I : localPoly T} (e : I.val = 1) :
    omega T I = 1 := by
  rw [omega_eval,e]
  change ⟪(T.Ω : T.H),(T.Ω : T.H)⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K, n]
  simp

theorem omega_sq {A D X : localPoly T} (d : IsAdj A.val D.val)
    (e : X.val = D.val * A.val) :
    omega T X = ((‖(A.val T.Ω : T.H)‖ ^ 2 : ℝ) : ℂ) := by
  rw [omega_eval,e]
  change ⟪(T.Ω : T.H),(D.val (A.val T.Ω) : T.H)⟫_ℂ = _
  rw [d.symm (A.val T.Ω) T.Ω]
  simp [inner_self_eq_norm_sq_to_K]

#print axioms SectorPurity.functional
#print axioms SectorPurity.omega
#print axioms SectorPurity.ident
#print axioms SectorPurity.omega_eval
#print axioms SectorPurity.omega_one
#print axioms SectorPurity.omega_sq
end SectorPurity
