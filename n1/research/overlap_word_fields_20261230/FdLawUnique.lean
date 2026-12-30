import FdLawClaim
import FdTestForms
import FdApprox

/-!
# Uniqueness using only the single-word values and the order-zero bound
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type}
variable {E : I → T.U.smooth} {K : Kernel T I} {F : OperatorField T}

theorem reads_span {G : OperatorField T}
    (d : LocalCore.Total T.U (Submodule.span ℂ (Set.range E)))
    (r : Reads E K F) (s : Reads E K G) (V : T.L) (f : Test)
    (v : T.U.smooth) (m : v ∈ Submodule.span ℂ (Set.range E)) :
    (F V f v : T.H) = (G V f v : T.H) := by
  have p := generating_entry E (F V f) (G V f)
    (fun i j => (r V f i j).symm.trans (s V f i j)) v m
  apply ext_inner_left ℂ
  have q : (fun w : T.H => ⟪w,(F V f v : T.H)⟫_ℂ) =
      (fun w : T.H => ⟪w,(G V f v : T.H)⟫_ℂ) := by
    refine Continuous.ext_on d (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨w,k,rfl⟩
    exact p w k
  exact congrFun q

theorem reads_unique {G : OperatorField T}
    (d : LocalCore.Total T.U (Submodule.span ℂ (Set.range E)))
    (a : Core T (Submodule.span ℂ (Set.range E)))
    (r : Reads E K F) (s : Reads E K G)
    (b : Bound (withField T F)) (c : Bound (withField T G)) : F = G := by
  refine LinearMap.ext fun V => LinearMap.ext fun f => LinearMap.ext fun v =>
    Subtype.ext ?_
  obtain ⟨u,m,k⟩ := a v
  have i := inserted (T := withField T F) b k V f
  have j := inserted (T := withField T G) c k V f
  exact tendsto_nhds_unique (i.congr (fun n => reads_span d r s V f (u n) (m n))) j

#print axioms FieldReconstruction.reads_span
#print axioms FieldReconstruction.reads_unique
end FieldReconstruction
