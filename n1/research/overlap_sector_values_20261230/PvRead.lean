import PvClaim
import PuEnd
import ChVEnd
import LoReflectEnd

/-!
# One-point values and reflected Ward representatives
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorValue ChiralValues SectorPurity
namespace PureMoments
variable {T : Theory}

theorem reflected : ReflectedClaim := by
  intro T K ι v F s a d h r t L c hc k
  have u := (LorentzReflect.group (v := v) (F := F) h r t).1
  obtain ⟨w,⟨b,f,_,_,_,i⟩,_⟩ := DominatedState.law s a _ (canonical T) L c hc k
  exact ⟨(i d).1,w,⟨b,f,u _ f,(i d).2⟩,fun _ g => vector_unique s g.1 b⟩

def mean (T : Theory) (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)) : T.L →ₗ[ℂ] ℂ where
  toFun V := ⟪(T.Ω : T.H),z V T.Ω⟫_ℂ
  map_add' V W := by simp
  map_smul' c V := by simp

theorem mean_eq (s : Seed T) {E : T.H → T.U.smooth} (p : Projection T E)
    {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} (q : Values T E z) (V : T.L) (h : Test) :
    ⟪(T.Ω : T.H),(T.field V h T.Ω : T.H)⟫_ℂ = (∫ x, h x) * mean T z V := by
  rw [proj_unique p] at q
  have e := q V h T.Ω
  rw [same (T := T) (v := T.Ω) s.vacuum_trans] at e
  rw [← test_proj (T := T) (u := T.Ω) s.vacuum_trans,e,inner_smul_right]
  rfl

#print axioms PureMoments.reflected
#print axioms PureMoments.mean
#print axioms PureMoments.mean_eq
end PureMoments
