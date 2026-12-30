import QlMove
import QlRows

/-!
# Simultaneous smoothing of a weak adjoint pair on the local domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

open GoT.Band
variable {A C : Module.End ℂ T.U.smooth}

/-- Test only against local vectors. -/
def WeakPair (T : Theory) (A : Module.End ℂ T.U.smooth) (p : T.H × T.H) : Prop :=
  ∀ v ∈ T.localVectors, ⟪(v : T.H),p.2⟫_ℂ = ⟪(A v : T.H),p.1⟫_ℂ

theorem smooth_pair (s : Seed T) (r : Row T A) (e : Dual T A C) (p : T.H × T.H)
    (h : WeakPair T A p) (f : Test) :
    (C ⟨smear T.U f p.1,smear_mem_smooth T.U f p.1⟩ : T.H) = smear T.U f p.2 := by
  apply total s
  intro P b
  let v := P T.Ω
  have l : v ∈ T.localVectors := (vector_iff v).mpr ⟨P,b,rfl⟩
  rw [e.symm _ v]
  change ⟪(A v : T.H),smear T.U f p.1⟫_ℂ = ⟪(v : T.H),smear T.U f p.2⟫_ℂ
  rw [smear_apply,smear_apply,← integral_inner (T.U.smear_integrable _ _),
    ← integral_inner (T.U.smear_integrable _ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [inner_smul_right,inner_smul_right,Move.inner_trans,Move.inner_trans]
  have u : T.U.move (-x) v ∈ T.localVectors :=
    LocalCore.stable ⟨s.vacuum_trans,s.field_trans⟩ v l (-x)
  have q := h _ u
  rw [shift s r _ v l] at q
  exact congrArg (fun z => f x * z) q.symm

#print axioms ChargeLift.WeakPair
#print axioms ChargeLift.smooth_pair
end ChargeLift
