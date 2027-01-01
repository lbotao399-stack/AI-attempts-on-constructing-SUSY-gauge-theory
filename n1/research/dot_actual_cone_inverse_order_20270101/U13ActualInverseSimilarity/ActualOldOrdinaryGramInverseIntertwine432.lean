import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Same exact original Gram intertwining, inverse follows from
actual V two-sided inverse and alias Gram unit, not an independently
fitted inverse. Works complex algebra, real unit later populated. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix
set_option maxHeartbeats 1000000
variable {K:Type*}[Fintype K][DecidableEq K]

theorem actualOldOrdinaryGramInverseIntertwine432(G A V Vi:Matrix K K ℂ)
    (hG:G*V=V*A)(hV:V*Vi=1)(hVi:Vi*V=1)(hA:IsUnit A.det):
    IsUnit G.det ∧ G⁻¹*V=V*A⁻¹:=by
  have he:G=V*A*Vi:=by
    calc
      _=G*(V*Vi):=by rw [hV,mul_one]
      _=(G*V)*Vi:=by rw [Matrix.mul_assoc]
      _=_:=by rw [hG]
  have hVd:IsUnit V.det:=(Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_iff_exists_inv.mpr ⟨Vi,hV⟩)
  have hVid:IsUnit Vi.det:=(Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_iff_exists_inv.mpr ⟨V,hVi⟩)
  have hGd:IsUnit G.det:=by rw [he,Matrix.det_mul,Matrix.det_mul];exact (hVd.mul hA).mul hVid
  refine ⟨hGd,?_⟩
  calc
    _=G⁻¹*(V*(A*A⁻¹)):=by rw [Matrix.mul_nonsing_inv _ hA,mul_one]
    _=G⁻¹*((V*A)*A⁻¹):=by simp [Matrix.mul_assoc]
    _=G⁻¹*((G*V)*A⁻¹):=by rw [hG]
    _=(G⁻¹*G)*V*A⁻¹:=by simp [Matrix.mul_assoc]
    _=_:=by rw [Matrix.nonsing_inv_mul _ hGd,one_mul]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryGramInverseIntertwine432
