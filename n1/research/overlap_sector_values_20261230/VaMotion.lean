import VcEnd
import GoT.Proof.VacuumValue

/-!
# Matrix elements on the full fixed space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

def coefficient (T : Theory) (V : T.L) (v w : T.U.smooth) : Test →ₗ[ℂ] ℂ where
  toFun h := ⟪(w : T.H),(T.field V h v : T.H)⟫_ℂ
  map_add' f g := by simp
  map_smul' c f := by simp

theorem fixed_energy {v : T.U.smooth} (h : Fixed T v) (n : ℕ) :
    T.U.energy n v = v := by
  have m : T.U.gen (EuclideanSpace.single 0 1) v = 0 := by
    apply Subtype.ext
    change fderiv ℝ (fun x => T.U.trans x v) 0 (EuclideanSpace.single 0 1) = (0 : T.H)
    rw [show (fun x => T.U.trans x v) = (fun _ => (v : T.H)) from funext h]
    simp
  have k : T.U.P 0 v = 0 := by rw [PoincareRep.P,LinearMap.smul_apply,m,smul_zero]
  unfold PoincareRep.energy
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,LinearMap.add_apply,
      Module.End.one_apply,k,add_zero]

#print axioms SectorValue.coefficient
#print axioms SectorValue.fixed_energy
end SectorValue
