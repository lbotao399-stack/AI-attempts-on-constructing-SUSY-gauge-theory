import LocalBounds.EuclideanRestriction
import LocalBounds.EuclideanSeries
/-! Radius-independent test shapes and ordinary o(1) errors
suffice for every insertion in the restricted rotation shell. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V I : Type} [AddCommGroup V] [Module ℂ V]
    {R : RotationFields V} {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {L : shellReadings euAnnulus V I} {P : Separated I V} {move : I → I} {κ : ℂ}

attribute [local instance] euRegularGroup

theorem Compose.eu_regular_series (parts : euParts R L) (series : shellSeries P L)
    {h : euFamilies} (a : h ∈ euRegular) (x O : V) :
    finiteShell P (fun n j => euRead L n h x O j) := by
  unfold euRegular at a
  induction a using Submodule.span_induction with
  | mem h e =>
    obtain ⟨k,g,w,rfl⟩ := e
    exact eu_generator_series parts series k g w x O
  | zero =>
    refine ⟨⊥,inferInstance,fun _ => 0,?_⟩
    intro j
    simp
  | add _ _ _ _ ha hb =>
    simpa only [map_add,LinearMap.add_apply,Pi.add_apply] using finite_shell_add ha hb
  | smul c _ _ ha =>
    simpa only [map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul] using
      finite_shell_scale ha (tendsto_const_nhds (x:=c))

theorem Compose.eu_shell_series (parts : euParts R L) (series : shellSeries P L) :
    shellSeries P (euShellRead L) :=
  (finite_shell_series _ _).mpr fun h x O => eu_regular_series parts series h.property x O

#print axioms XuGap.Compose.eu_regular_series
#print axioms XuGap.Compose.eu_shell_series
end XuGap
