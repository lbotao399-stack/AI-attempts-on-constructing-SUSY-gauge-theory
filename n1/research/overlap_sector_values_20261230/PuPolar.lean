import PuSquare

/-!
# Two shifted squares recover any weak intertwiner
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

theorem cross_term (s : Seed T) (q : Parts T)
    (B : T.H →L[ℂ] T.H) (p : Single T B) (z : ℂ) :
    ∃ c : ℂ, ∀ v : T.H, z • B.adjoint v + conj z • B v = c • v := by
  have l := plus p (multiple s z)
  obtain ⟨d,f⟩ := square_scalar s q _ l
  obtain ⟨b,h⟩ := square_scalar s q _ p
  refine ⟨d - b - conj z * z,?_⟩
  intro v
  have r := congrArg (fun X : T.H →L[ℂ] T.H => X v) f
  have t : B.adjoint (B v) = b • v := congrArg (fun X : T.H →L[ℂ] T.H => X v) h
  have ai : (1 : T.H →L[ℂ] T.H).adjoint = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply]
  simp only [ContinuousLinearMap.comp_apply,map_add,map_smulₛₗ,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,ai,map_smul,RingHom.id_apply,smul_add,t] at r
  rw [sub_smul,sub_smul,← r,mul_smul]
  module

theorem parts_scalar (s : Seed T) (q : Parts T) : Scalar T := by
  intro B p
  obtain ⟨c,h⟩ := cross_term s q B p 1
  obtain ⟨d,k⟩ := cross_term s q B p Complex.I
  refine ⟨(2:ℂ)⁻¹ * (c + Complex.I * d),ContinuousLinearMap.ext ?_⟩
  intro v
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,mul_smul,
    add_smul,mul_smul,← h,← k,map_one,one_smul,Complex.conj_I,
    smul_add Complex.I,smul_smul Complex.I,smul_smul Complex.I,Complex.I_mul_I,mul_neg,Complex.I_mul_I]
  module

#print axioms SectorPurity.cross_term
#print axioms SectorPurity.parts_scalar
end SectorPurity
