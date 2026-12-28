import XuGap.DetectParity
import XuGap.AngularTests

/-!
# Exterior probes need cover only a total set of states before the time buffers
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)

def MultipletChart.dampedPoint (s : V) : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun y := C.point s (J.buffered x) (J.buffered y)
      map_add' a b := by simp only [point,map_add]; ring
      map_smul' c a := by
        simp only [point,map_smul,RingHom.id_apply,smul_eq_mul]
        ring }
  map_add' a b := by
    apply LinearMap.ext
    intro y
    change C.point s (J.buffered (a+b)) (J.buffered y) =
      C.point s (J.buffered a) (J.buffered y) + C.point s (J.buffered b) (J.buffered y)
    simp only [point,map_add,LinearMap.add_apply]
    ring
  map_smul' c a := by
    apply LinearMap.ext
    intro y
    change C.point s (J.buffered (c • a)) (J.buffered y) =
      star c * C.point s (J.buffered a) (J.buffered y)
    simp only [point,map_smulₛₗ,map_smul,LinearMap.smul_apply,smul_eq_mul,starRingEnd_apply,RingHom.id_apply]
    ring

theorem MultipletChart.total_ext (D : Set H) (hd : Dense (Submodule.span ℂ D : Set H)) {s v : V}
    (h : ∀ x ∈ D, ∀ y ∈ D, C.point s (J.buffered x) (J.buffered y) =
      C.point v (J.buffered x) (J.buffered y)) (a b : J.resolution.smooth) :
    C.point s a b = C.point v a b := by
  apply C.buffered_ext _ hd _ a b
  intro x hx y hy
  change C.dampedPoint s x y = C.dampedPoint v x y
  change x ∈ Submodule.span ℂ D at hx
  change y ∈ Submodule.span ℂ D at hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add _ _ _ _ a b => rw [map_add,map_add,a,b]
    | smul _ _ _ a => rw [map_smul,map_smul,a]
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,a,b]
  | smul _ _ _ a => rw [map_smulₛₗ,map_smulₛₗ,LinearMap.smul_apply,LinearMap.smul_apply,a]

#print axioms XuGap.MultipletChart.total_ext

end XuGap
