import FdWeak
import GoT.Lib.Deriv
import GoT.Lib.Labels
import GoT.Lib.Move

/-!
# Weak operator tests on total subspaces using only formal adjoints
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

variable {W : Submodule ℂ T.U.smooth}

def Partner (T : Theory) (A : T.U.smooth → T.H) : Prop :=
  ∀ w : T.U.smooth, ∃ z : T.H, ∀ v : T.U.smooth,
    ⟪(w : T.H),A v⟫_ℂ = ⟪z,(v : T.H)⟫_ℂ

theorem determine (d : LocalCore.Total T.U W) {A B : T.U.smooth → T.H}
    (a : Partner T A) (b : Partner T B)
    (h : ∀ v ∈ W, ∀ w ∈ W, ⟪(w : T.H),A v⟫_ℂ = ⟪(w : T.H),B v⟫_ℂ) :
    ∀ v, A v = B v := by
  intro v
  apply ext_inner_left ℂ
  have e : (fun w : T.H => ⟪w,A v⟫_ℂ) = fun w : T.H => ⟪w,B v⟫_ℂ := by
    refine Continuous.ext_on d (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨w,k,rfl⟩
    obtain ⟨x,r⟩ := a w
    obtain ⟨y,t⟩ := b w
    have f : (fun u : T.H => ⟪x,u⟫_ℂ) = fun u : T.H => ⟪y,u⟫_ℂ := by
      refine Continuous.ext_on d (by fun_prop) (by fun_prop) ?_
      rintro _ ⟨u,j,rfl⟩
      exact (r u).symm.trans ((h u j w k).trans (t u))
    exact (r v).trans ((congrFun f v).trans (t v).symm)
  exact congrFun e

theorem product_partner (a : Adjoints T) (V Z : T.L) (f g : Test) :
    Partner T (fun v => T.field V f (T.field Z g v)) := by
  intro w
  refine ⟨_,fun v => (a V f _ (Deriv.cj_apply f) _ w).trans
    (a Z g _ (Deriv.cj_apply g) v _)⟩

theorem scalar_partner {A : T.U.smooth → T.H} (a : Partner T A) (c : ℂ) :
    Partner T (fun v => c • A v) := by
  intro w
  obtain ⟨y,j⟩ := a w
  refine ⟨conj c • y,fun v => ?_⟩
  rw [inner_smul_right,inner_smul_left,starRingEnd_self_apply,j]

#print axioms FieldReconstruction.Partner
#print axioms FieldReconstruction.determine
#print axioms FieldReconstruction.product_partner
#print axioms FieldReconstruction.scalar_partner
end FieldReconstruction
