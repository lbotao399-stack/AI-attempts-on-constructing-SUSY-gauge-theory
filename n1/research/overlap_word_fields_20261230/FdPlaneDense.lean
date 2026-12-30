import FdPlaneClaim
import FdSharpJoint
import FdApprox
import EbWGraph
import OsForm

/-!
# Promote a sesquilinear identity from individual words by joint graph convergence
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
variable {E : I → T.U.smooth} {K : Kernel T I} {A : MatrixForm T}

def GraphForm (T : Theory) (L : T.U.smooth →ₗ[ℂ] T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ) : Prop :=
  ∀ {u y : ℕ → T.U.smooth} {v w : T.U.smooth}, Converges T u v → Converges T y w →
    Tendsto (fun n => L (u n) (y n)) atTop (𝓝 (L v w))

theorem plane_limit (b : SharpBound A) (V : T.L) (f : Test) : GraphForm T (A V f) := by
  intro u y v w h j
  obtain ⟨N,m,C,P,_,d⟩ := b V
  have p (k : ℕ) {z : ℕ → T.U.smooth} {g : T.U.smooth} (a : Converges T z g) :
      Tendsto (fun n => (T.U.energy k (z n) : T.H)) atTop (𝓝 (T.U.energy k g : T.H)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [map_sub,Submodule.coe_sub,norm_sub_rev (T.U.energy k g : T.H)] using a k
  exact form_limit (fun _ => A V f) N m (C * P.sup (schwartzSeminormFamily ℂ E4 ℂ) f)
    (fun _ => d f) (p N h) (p m j) tendsto_const_nhds

theorem plane_lift (c : Core T (Submodule.span ℂ (Set.range E)))
    (L R : T.U.smooth →ₗ[ℂ] T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ)
    (l : GraphForm T L) (r : GraphForm T R) (q : ∀ i j, L (E i) (E j) = R (E i) (E j)) : L = R := by
  have d : ∀ v ∈ Submodule.span ℂ (Set.range E), ∀ w ∈ Submodule.span ℂ (Set.range E),
      L v w = R v w := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j,rfl⟩ := hw
        exact q i j
      | zero => simp
      | add x y _ _ p t => rw [map_add,map_add,p,t]
      | smul a x _ p => rw [map_smulₛₗ,map_smulₛₗ,p]
    | zero => intros; simp
    | add x y _ _ p t =>
      intro w hw
      rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,p w hw,t w hw]
    | smul a x _ p =>
      intro w hw
      rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,p w hw]
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  obtain ⟨u,i,j⟩ := c v
  obtain ⟨y,a,g⟩ := c w
  exact tendsto_nhds_unique ((l j g).congr (fun n => d _ (i n) _ (a n))) (r j g)

theorem plane_entry (r : Matches E K A) (V : T.L) (f : Test) (i j : I) :
    A V f (E i) (E j) = K V f j i := by
  have h := r V f (OsReflection.atom i) (OsReflection.atom j)
  rw [OsReflection.on_atoms,read_atom,read_atom] at h
  exact h

theorem plane_trace (c : Core T (Submodule.span ℂ (Set.range E)))
    (r : Matches E K A) (b : SharpBound A) : PlaneTrace K ↔ TraceZero A := by
  constructor
  · intro h V f g k
    refine plane_lift c _ _ (plane_limit b V f) (plane_limit b V g) (fun i j => ?_)
    rw [plane_entry r,plane_entry r,h V f g k]
  · intro h V f g k
    funext j i
    rw [← plane_entry r,← plane_entry r,h V f g k]

#print axioms FieldReconstruction.GraphForm
#print axioms FieldReconstruction.plane_limit
#print axioms FieldReconstruction.plane_lift
#print axioms FieldReconstruction.plane_entry
#print axioms FieldReconstruction.plane_trace
end FieldReconstruction
